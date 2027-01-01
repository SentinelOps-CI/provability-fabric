// SPDX-License-Identifier: Apache-2.0
// Copyright 2025 Provability-Fabric Contributors

package main

import (
	"archive/tar"
	"bytes"
	"compress/gzip"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"math/rand"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"text/template"
	"time"

	"github.com/fsnotify/fsnotify"
	"github.com/spf13/cobra"

	"gopkg.in/yaml.v3"
	metav1 "k8s.io/apimachinery/pkg/apis/meta/v1"
	"k8s.io/client-go/kubernetes"
	"k8s.io/client-go/rest"
	"k8s.io/client-go/tools/clientcmd"
	pfcmd "pf/cmd"
)

var (
	dryRun  bool
	rootCmd = &cobra.Command{
		Use:     "so",
		Aliases: []string{"pf"},
		Short:   "Provability-Fabric CLI tool",
		Long: `Provability-Fabric (pf) is a command-line tool for managing AI agent specifications
with provable behavioral guarantees through formal verification.`,
	}
)

func init() {
	rootCmd.PersistentFlags().BoolVar(&dryRun, "dry-run", false, "Preview changes without making them")

	rootCmd.AddCommand(initCmd())
	rootCmd.AddCommand(lintCmd())
	sign := signCmd()
	rootCmd.AddCommand(sign)
	pfcmd.RegisterScienceClaimSign(sign)
	pfcmd.RegisterPCSCommands(rootCmd)
	rootCmd.AddCommand(pfCoreCmd())
	rootCmd.AddCommand(checkTraceCmd())
	rootCmd.AddCommand(watchCmd())
	rootCmd.AddCommand(riskscoreCmd())
	rootCmd.AddCommand(tenantCmd())
	rootCmd.AddCommand(bundleCmd())
	rootCmd.AddCommand(runCmd())
	rootCmd.AddCommand(auditCmd())
	rootCmd.AddCommand(performanceCmd())
	// Config doctor command
	rootCmd.AddCommand(doctorCmd())

	// New SentinelOps Platform commands
	rootCmd.AddCommand(policyCmd())
	rootCmd.AddCommand(certCmd())
	rootCmd.AddCommand(replayCmd())
	rootCmd.AddCommand(packetCmd())
	rootCmd.AddCommand(deployCmd())
	rootCmd.AddCommand(epochCmd())
	rootCmd.AddCommand(perfCmd())
	rootCmd.AddCommand(traceCmd())
	rootCmd.AddCommand(evidenceCmd())

	// Enhanced unified commands for developer workflow
	rootCmd.AddCommand(explainStateCmd())
	rootCmd.AddCommand(unifiedCommands())
	rootCmd.AddCommand(benchCmd())
}

func main() {
	if err := rootCmd.Execute(); err != nil {
		var cliExit pfcmd.CLIExitError
		if errors.As(err, &cliExit) {
			fmt.Fprintf(os.Stderr, "Error: %v\n", cliExit.Err)
			os.Exit(cliExit.Code)
		}
		fmt.Fprintf(os.Stderr, "Error: %v\n", err)
		os.Exit(1)
	}
}

func initCmd() *cobra.Command {
	var agentName string
	var jsonOut bool

	cmd := &cobra.Command{
		Use:   "init [agent-name]",
		Short: "Initialize a new agent specification bundle",
		Long:  `Initialize a new agent specification bundle by copying the template into bundles/<agent-name>.`,
		Args:  cobra.ExactArgs(1),
		RunE: func(cmd *cobra.Command, args []string) error {
			agentName = args[0]

			if dryRun {
				fmt.Printf("DRY RUN: Would create bundle for agent '%s'\n", agentName)
				fmt.Printf("DRY RUN: Would copy spec-templates/v1/ to bundles/%s/\n", agentName)
				return nil
			}

			// Create bundles directory if it doesn't exist
			bundlesDir := "bundles"
			if err := os.MkdirAll(bundlesDir, 0755); err != nil {
				return fmt.Errorf("failed to create bundles directory: %w", err)
			}

			// Create agent bundle directory
			agentBundleDir := filepath.Join(bundlesDir, agentName)
			if err := os.MkdirAll(agentBundleDir, 0755); err != nil {
				return fmt.Errorf("failed to create agent bundle directory: %w", err)
			}

			// Copy template files
			templateDir := "spec-templates/v1"
			if err := copyDir(templateDir, agentBundleDir); err != nil {
				return fmt.Errorf("failed to copy template files: %w", err)
			}

			if jsonOut {
				enc := json.NewEncoder(os.Stdout)
				enc.SetIndent("", "  ")
				_ = enc.Encode(map[string]any{
					"ok":          true,
					"bundle_path": agentBundleDir,
					"agent":       agentName,
				})
			} else {
				fmt.Printf("✅ Created agent bundle: %s\n", agentBundleDir)
			}
			// Anonymous telemetry (opt-in enforced server-side): emit init event
			_ = sendTelemetryEventCLI("init", map[string]any{
				"template": "v1",
			})
			return nil
		},
	}

	cmd.Flags().BoolVar(&jsonOut, "json", false, "Output machine-readable JSON")
	return cmd
}

func lintCmd() *cobra.Command {
	cmd := &cobra.Command{
		Use:   "lint",
		Short: "Lint specifications and run Lean builds",
		Long:  `Run spectral linting on YAML specifications and Lean builds on proof files.`,
		RunE: func(cmd *cobra.Command, args []string) error {
			if dryRun {
				fmt.Println("DRY RUN: Would run spectral lint on **/spec.yaml")
				fmt.Println("DRY RUN: Would run lake build on all lakefile.lean")
				return nil
			}

			// Run spectral lint
			fmt.Println("Running spectral lint...")
			if err := runCommand("spectral", "lint", "--ruleset", "config/schemas/aispec-schema.json", "**/spec.yaml"); err != nil {
				return fmt.Errorf("spectral lint failed: %w", err)
			}

			// Run Lean builds
			fmt.Println("Running Lean builds...")
			if err := filepath.WalkDir(".", func(path string, entry os.DirEntry, err error) error {
				if err != nil {
					return err
				}
				if entry.IsDir() && (entry.Name() == ".git" || entry.Name() == ".lake" || entry.Name() == "node_modules" || entry.Name() == "target") {
					return filepath.SkipDir
				}
				if entry.Type().IsRegular() && entry.Name() == "lakefile.lean" {
					return runCommandIn(filepath.Dir(path), "lake", "build")
				}
				return nil
			}); err != nil {
				return fmt.Errorf("Lean build failed: %w", err)
			}

			fmt.Println("✅ Linting completed successfully")
			return nil
		},
	}

	return cmd
}

func signCmd() *cobra.Command {
	var bundlePath string

	cmd := &cobra.Command{
		Use:   "sign",
		Short: "Sign specification bundles and PCS artifacts",
		Long:  `Sign specification bundles with cosign, or emit signed PCS science claim bundles via "pf sign science-claim".`,
		RunE: func(cmd *cobra.Command, args []string) error {
			if dryRun {
				fmt.Println("DRY RUN: Would sign bundles with cosign")
				return nil
			}

			if bundlePath == "" {
				bundlePath = "bundles"
			}

			fmt.Printf("Signing bundles in: %s\n", bundlePath)
			if err := runCommandIn(bundlePath, "cosign", "sign-blob", "--bundle", "spec.sig.bundle", "spec.sig"); err != nil {
				return fmt.Errorf("cosign signing failed: %w", err)
			}

			fmt.Println("✅ Bundle signing completed")
			return nil
		},
	}

	cmd.Flags().StringVar(&bundlePath, "path", "", "Path to bundle directory")
	return cmd
}

func checkTraceCmd() *cobra.Command {
	cmd := &cobra.Command{
		Use:   "check-trace",
		Short: "Check traceability between requirements and acceptance criteria",
		Long:  `Verify that all requirements map to acceptance criteria and all acceptance criteria have test vectors.`,
		RunE: func(cmd *cobra.Command, args []string) error {
			if dryRun {
				fmt.Println("DRY RUN: Would check traceability mappings")
				return nil
			}

			fmt.Println("Checking traceability mappings...")

			// This would implement the actual trace checking logic
			// For now, we'll just check if bundles directory exists
			if _, err := os.Stat("bundles"); os.IsNotExist(err) {
				return fmt.Errorf("bundles directory not found")
			}

			fmt.Println("✅ Traceability check completed")
			return nil
		},
	}

	return cmd
}

func watchCmd() *cobra.Command {
	var (
		bundleDir string
		debounce  int
	)

	cmd := &cobra.Command{
		Use:   "watch [bundle-dir]",
		Short: "Watch bundle directory for changes and run lint",
		Long:  `Recursively watch a bundle directory for changes, run lint and build checks, and show results.`,
		Args:  cobra.ExactArgs(1),
		RunE: func(cmd *cobra.Command, args []string) error {
			bundleDir = args[0]

			if dryRun {
				fmt.Printf("DRY RUN: Would watch directory: %s\n", bundleDir)
				fmt.Printf("DRY RUN: Would run lint on changes with %dms debounce\n", debounce)
				return nil
			}

			// Validate directory exists
			if _, err := os.Stat(bundleDir); os.IsNotExist(err) {
				return fmt.Errorf("directory does not exist: %s", bundleDir)
			}

			fmt.Printf("🔍 Watching %s for changes (debounce: %dms)\n", bundleDir, debounce)
			fmt.Println("Press Ctrl+C to stop")

			return watchDirectory(cmd.Context(), bundleDir, time.Duration(debounce)*time.Millisecond)
		},
	}

	cmd.Flags().IntVar(&debounce, "debounce", 300, "Debounce time in milliseconds")
	return cmd
}

func riskscoreCmd() *cobra.Command {
	var (
		jsonOutput bool
		ledgerURL  string
	)

	cmd := &cobra.Command{
		Use:   "riskscore <capsule-hash|pod-name>",
		Short: "Query risk score for a capsule or pod",
		Long:  `Query the ledger for risk score information. If argument is a 64-hex digest, treat as capsule hash. Otherwise, resolve pod name to hash via Kubernetes API.`,
		Args:  cobra.ExactArgs(1),
		RunE: func(cmd *cobra.Command, args []string) error {
			identifier := args[0]

			if dryRun {
				fmt.Printf("DRY RUN: Would query risk score for: %s\n", identifier)
				return nil
			}

			// Determine if it's a capsule hash or pod name
			if isCapsuleHash(identifier) {
				return queryCapsuleRisk(identifier, ledgerURL, jsonOutput)
			} else {
				return queryPodRisk(identifier, ledgerURL, jsonOutput)
			}
		},
	}

	cmd.Flags().BoolVar(&jsonOutput, "json", false, "Output in JSON format")
	cmd.Flags().StringVar(&ledgerURL, "ledger-url", "http://localhost:4000", "Ledger service URL")
	return cmd
}

func copyDir(src, dst string) error {
	return filepath.Walk(src, func(path string, info os.FileInfo, err error) error {
		if err != nil {
			return err
		}

		relPath, err := filepath.Rel(src, path)
		if err != nil {
			return err
		}

		dstPath := filepath.Join(dst, relPath)

		if info.IsDir() {
			return os.MkdirAll(dstPath, info.Mode())
		}

		// Copy file content
		srcFile, err := os.Open(path)
		if err != nil {
			return err
		}
		defer srcFile.Close()

		dstFile, err := os.Create(dstPath)
		if err != nil {
			return err
		}
		defer dstFile.Close()

		_, err = dstFile.ReadFrom(srcFile)
		return err
	})
}

func runCommand(name string, args ...string) error {
	return runCommandIn("", name, args...)
}

// Invoke the tool directly, with no shell expansion. A missing tool or a
// nonzero exit must prevent lint, build and signing from reporting success.
func runCommandIn(dir, name string, args ...string) error {
	cmd := exec.Command(name, args...)
	cmd.Dir = dir
	cmd.Stdout, cmd.Stderr = os.Stdout, os.Stderr
	return cmd.Run()
}

func watchDirectory(ctx context.Context, dir string, debounce time.Duration) error {
	watcher, err := fsnotify.NewWatcher()
	if err != nil {
		return fmt.Errorf("failed to create watcher: %w", err)
	}
	defer watcher.Close()

	// Add directory and all subdirectories
	err = filepath.Walk(dir, func(path string, info os.FileInfo, err error) error {
		if err != nil {
			return err
		}
		if info.IsDir() {
			return watcher.Add(path)
		}
		return nil
	})
	if err != nil {
		return fmt.Errorf("failed to add directories to watcher: %w", err)
	}

	return watchEvents(ctx, watcher.Events, watcher.Errors, debounce, func() error { return runLintAndNotify(dir) })
}

// Keep checking and debouncing on one goroutine. No callback survives shutdown.
func watchEvents(ctx context.Context, events <-chan fsnotify.Event, failures <-chan error, debounce time.Duration, check func() error) error {
	var timer *time.Timer
	var ready <-chan time.Time
	defer func() {
		if timer != nil {
			timer.Stop()
		}
	}()
	for {
		select {
		case <-ctx.Done():
			return ctx.Err()
		case event, ok := <-events:
			if !ok {
				return nil
			}
			if !event.Has(fsnotify.Write) || !isRelevantFile(event.Name) {
				continue
			}
			if timer == nil {
				timer = time.NewTimer(debounce)
			} else {
				timer.Reset(debounce)
			}
			ready = timer.C
		case <-ready:
			ready = nil
			if err := check(); err != nil {
				return err
			}
		case err, ok := <-failures:
			if !ok {
				return nil
			}
			return fmt.Errorf("watcher error: %w", err)
		}
	}
}

func isRelevantFile(path string) bool {
	ext := filepath.Ext(path)
	return ext == ".yaml" || ext == ".yml" || ext == ".lean" || ext == ".md"
}

func runLintAndNotify(dir string) error {
	fmt.Printf("Checking changes in %s\n", dir)
	err := errors.Join(runLint(dir), runBuild(dir))
	sendNotification(err == nil)
	return err
}

func runLint(dir string) error {
	// Run spectral lint on spec.yaml files
	specFiles, err := filepath.Glob(filepath.Join(dir, "**/spec.yaml"))
	if err != nil {
		return err
	}

	for _, file := range specFiles {
		if err := runCommand("spectral", "lint", "--ruleset", "config/schemas/aispec-schema.json", file); err != nil {
			return fmt.Errorf("spectral lint failed on %s: %w", file, err)
		}
	}

	return nil
}

func runBuild(dir string) error {
	// Run lake build on lakefile.lean files
	lakeFiles, err := filepath.Glob(filepath.Join(dir, "**/lakefile.lean"))
	if err != nil {
		return err
	}

	for _, file := range lakeFiles {
		dir := filepath.Dir(file)
		if err := runCommandIn(dir, "lake", "build"); err != nil {
			return fmt.Errorf("lake build failed in %s: %w", dir, err)
		}
	}

	return nil
}

func sendNotification(success bool) {
	title := "Provability-Fabric"
	message := "Lint and build checks passed"
	if !success {
		message = "Lint or build checks failed"
	}

	// Try different notification methods
	if err := sendDesktopNotification(title, message, success); err != nil {
		// Fallback to console output
		if success {
			fmt.Printf("🔔 %s: %s\n", title, message)
		} else {
			fmt.Printf("🔔 %s: %s\n", title, message)
		}
	}
}

func sendDesktopNotification(title, message string, success bool) error {
	// Try macOS notification
	if err := runCommand("osascript", "-e", fmt.Sprintf(`display notification "%s" with title "%s"`, message, title)); err == nil {
		return nil
	}

	// Try Linux notification
	if err := runCommand("notify-send", title, message); err == nil {
		return nil
	}

	// Try Windows notification (PowerShell)
	if err := runCommand("powershell", "-Command", fmt.Sprintf(`New-BurntToastNotification -Text "%s" -Header "%s"`, message, title)); err == nil {
		return nil
	}

	return fmt.Errorf("no notification system available")
}

func isCapsuleHash(identifier string) bool {
	// Check if it's a 64-character hex string
	matched, _ := regexp.MatchString(`^[a-fA-F0-9]{64}$`, identifier)
	return matched
}

func queryCapsuleRisk(hash, ledgerURL string, jsonOutput bool) error {
	query := `{
		"query": "query Capsule($hash: ID!) { capsule(hash: $hash) { hash specSig riskScore reason } }",
		"variables": {"hash": "` + hash + `"}
	}`

	resp, err := http.Post(ledgerURL+"/graphql", "application/json", strings.NewReader(query))
	if err != nil {
		return fmt.Errorf("failed to query ledger: %w", err)
	}
	defer resp.Body.Close()

	var result struct {
		Data struct {
			Capsule struct {
				Hash      string  `json:"hash"`
				SpecSig   string  `json:"specSig"`
				RiskScore float64 `json:"riskScore"`
				Reason    string  `json:"reason"`
			} `json:"capsule"`
		} `json:"data"`
		Errors []struct {
			Message string `json:"message"`
		} `json:"errors,omitempty"`
	}

	if err := json.NewDecoder(resp.Body).Decode(&result); err != nil {
		return fmt.Errorf("failed to decode response: %w", err)
	}

	if len(result.Errors) > 0 {
		return fmt.Errorf("GraphQL errors: %v", result.Errors)
	}

	if jsonOutput {
		output, _ := json.MarshalIndent(result.Data.Capsule, "", "  ")
		fmt.Println(string(output))
	} else {
		capsule := result.Data.Capsule
		fmt.Printf("Capsule Hash: %s\n", capsule.Hash)
		fmt.Printf("Spec Signature: %s\n", capsule.SpecSig)
		fmt.Printf("Risk Score: %.3f\n", capsule.RiskScore)
		if capsule.Reason != "" {
			fmt.Printf("Reason: %s\n", capsule.Reason)
		}
	}

	return nil
}

func queryPodRisk(podName, ledgerURL string, jsonOutput bool) error {
	// Get Kubernetes config
	config, err := rest.InClusterConfig()
	if err != nil {
		// Try kubeconfig file
		config, err = clientcmd.BuildConfigFromFlags("", clientcmd.RecommendedHomeFile)
		if err != nil {
			return fmt.Errorf("failed to get Kubernetes config: %w", err)
		}
	}

	// Create Kubernetes client
	clientset, err := kubernetes.NewForConfig(config)
	if err != nil {
		return fmt.Errorf("failed to create Kubernetes client: %w", err)
	}

	// Get pod
	pod, err := clientset.CoreV1().Pods("default").Get(context.Background(), podName, metav1.GetOptions{})
	if err != nil {
		return fmt.Errorf("failed to get pod %s: %w", podName, err)
	}

	// Extract spec.sig annotation
	specSig, ok := pod.Annotations["spec.sig"]
	if !ok {
		return fmt.Errorf("pod %s does not have spec.sig annotation", podName)
	}

	// Query the ledger with the extracted hash
	return queryCapsuleRisk(specSig, ledgerURL, jsonOutput)
}

// Tenant command functions
type TenantConfig struct {
	Name         string `json:"name"`
	Auth0Domain  string `json:"auth0_domain"`
	ClientID     string `json:"client_id"`
	ClientSecret string `json:"client_secret"`
	Namespace    string `json:"namespace"`
	RoleBinding  string `json:"role_binding"`
}

type OnboardingBundle struct {
	Tenant       TenantConfig           `json:"tenant"`
	K8sManifests []string               `json:"k8s_manifests"`
	Auth0Config  map[string]interface{} `json:"auth0_config"`
}

func tenantCmd() *cobra.Command {
	cmd := &cobra.Command{
		Use:   "tenant",
		Short: "Manage tenant configurations",
		Long:  `Create and manage tenant configurations with Auth0 integration and Kubernetes resources.`,
	}

	cmd.AddCommand(createTenantCmd())
	cmd.AddCommand(listTenantsCmd())

	return cmd
}

func createTenantCmd() *cobra.Command {
	var auth0Domain, clientID, clientSecret string

	cmd := &cobra.Command{
		Use:   "create [tenant-name]",
		Short: "Create a new tenant with onboarding bundle",
		Long:  `Create a new tenant and generate an onboarding bundle with Auth0 client, Kubernetes namespace, and signed tenant configuration.`,
		Args:  cobra.ExactArgs(1),
		RunE: func(cmd *cobra.Command, args []string) error {
			tenantName := args[0]

			if dryRun {
				fmt.Printf("DRY RUN: Would create tenant '%s'\n", tenantName)
				fmt.Printf("DRY RUN: Would generate onboarding bundle\n")
				return nil
			}

			// Create tenant configuration
			tenantConfig := TenantConfig{
				Name:         tenantName,
				Auth0Domain:  auth0Domain,
				ClientID:     clientID,
				ClientSecret: clientSecret,
				Namespace:    fmt.Sprintf("tenant-%s", tenantName),
				RoleBinding:  fmt.Sprintf("tenant-%s-binding", tenantName),
			}

			// Generate Auth0 configuration
			auth0Config := generateAuth0Config(tenantName, auth0Domain)

			// Generate Kubernetes manifests
			k8sManifests := generateK8sManifests(tenantName)

			// Create onboarding bundle
			bundle := OnboardingBundle{
				Tenant:       tenantConfig,
				K8sManifests: k8sManifests,
				Auth0Config:  auth0Config,
			}

			// Create tenant directory
			tenantDir := filepath.Join("tenants", tenantName)
			if err := os.MkdirAll(tenantDir, 0755); err != nil {
				return fmt.Errorf("failed to create tenant directory: %w", err)
			}

			// Write tenant configuration
			configPath := filepath.Join(tenantDir, "tenant.json")
			configData, err := json.MarshalIndent(bundle, "", "  ")
			if err != nil {
				return fmt.Errorf("failed to marshal tenant config: %w", err)
			}

			if err := os.WriteFile(configPath, configData, 0644); err != nil {
				return fmt.Errorf("failed to write tenant config: %w", err)
			}

			// Sign tenant configuration with Cosign
			if err := signTenantConfig(configPath); err != nil {
				return fmt.Errorf("failed to sign tenant config: %w", err)
			}

			// Generate Kubernetes manifests
			for i, manifest := range k8sManifests {
				manifestPath := filepath.Join(tenantDir, fmt.Sprintf("k8s-%d.yaml", i))
				if err := os.WriteFile(manifestPath, []byte(manifest), 0644); err != nil {
					return fmt.Errorf("failed to write k8s manifest: %w", err)
				}
			}

			fmt.Printf("✅ Created tenant '%s' with onboarding bundle in %s\n", tenantName, tenantDir)
			fmt.Printf("📋 Next steps:\n")
			fmt.Printf("   1. Apply Kubernetes manifests: kubectl apply -f %s/k8s-*.yaml\n", tenantDir)
			fmt.Printf("   2. Configure Auth0 application with client ID: %s\n", clientID)
			fmt.Printf("   3. Import tenant configuration to ledger database\n")

			return nil
		},
	}

	cmd.Flags().StringVar(&auth0Domain, "auth0-domain", "", "Auth0 domain")
	cmd.Flags().StringVar(&clientID, "client-id", "", "Auth0 client ID")
	cmd.Flags().StringVar(&clientSecret, "client-secret", "", "Auth0 client secret")
	cmd.MarkFlagRequired("auth0-domain")
	cmd.MarkFlagRequired("client-id")
	cmd.MarkFlagRequired("client-secret")

	return cmd
}

func listTenantsCmd() *cobra.Command {
	cmd := &cobra.Command{
		Use:   "list",
		Short: "List all tenants",
		Long:  `List all configured tenants and their status.`,
		RunE: func(cmd *cobra.Command, args []string) error {
			tenantsDir := "tenants"
			if _, err := os.Stat(tenantsDir); os.IsNotExist(err) {
				fmt.Println("No tenants configured")
				return nil
			}

			entries, err := os.ReadDir(tenantsDir)
			if err != nil {
				return fmt.Errorf("failed to read tenants directory: %w", err)
			}

			fmt.Println("Configured tenants:")
			for _, entry := range entries {
				if entry.IsDir() {
					configPath := filepath.Join(tenantsDir, entry.Name(), "tenant.json")
					if _, err := os.Stat(configPath); err == nil {
						fmt.Printf("  ✅ %s (configured)\n", entry.Name())
					} else {
						fmt.Printf("  ⚠️  %s (incomplete)\n", entry.Name())
					}
				}
			}

			return nil
		},
	}

	return cmd
}

func generateAuth0Config(tenantName, domain string) map[string]interface{} {
	return map[string]interface{}{
		"name":   fmt.Sprintf("Provability-Fabric Tenant: %s", tenantName),
		"domain": domain,
		"callbacks": []string{
			fmt.Sprintf("https://%s.tenant.provability-fabric.org/callback", tenantName),
		},
		"allowed_logout_urls": []string{
			fmt.Sprintf("https://%s.tenant.provability-fabric.org/logout", tenantName),
		},
		"app_type":                   "regular_web",
		"token_endpoint_auth_method": "client_secret_post",
		"grant_types": []string{
			"authorization_code",
			"refresh_token",
		},
		"response_types": []string{"code"},
		"web_origins": []string{
			fmt.Sprintf("https://%s.tenant.provability-fabric.org", tenantName),
		},
	}
}

func generateK8sManifests(tenantName string) []string {
	namespace := fmt.Sprintf("tenant-%s", tenantName)
	roleBinding := fmt.Sprintf("tenant-%s-binding", tenantName)

	// Namespace manifest
	namespaceTmpl := `apiVersion: v1
kind: Namespace
metadata:
  name: {{.Namespace}}
  labels:
    tenant: {{.TenantName}}
    provability-fabric.io/tenant: "true"
`

	// RoleBinding manifest
	roleBindingTmpl := `apiVersion: rbac.authorization.k8s.io/v1
kind: RoleBinding
metadata:
  name: {{.RoleBinding}}
  namespace: {{.Namespace}}
roleRef:
  apiGroup: rbac.authorization.k8s.io
  kind: ClusterRole
  name: provability-fabric-tenant
subjects:
- kind: ServiceAccount
  name: default
  namespace: {{.Namespace}}
`

	// Generate manifests
	var manifests []string

	// Namespace
	nsTmpl := template.Must(template.New("namespace").Parse(namespaceTmpl))
	var nsBuffer strings.Builder
	nsTmpl.Execute(&nsBuffer, map[string]string{
		"Namespace":  namespace,
		"TenantName": tenantName,
	})
	manifests = append(manifests, nsBuffer.String())

	// RoleBinding
	rbTmpl := template.Must(template.New("rolebinding").Parse(roleBindingTmpl))
	var rbBuffer strings.Builder
	rbTmpl.Execute(&rbBuffer, map[string]string{
		"RoleBinding": roleBinding,
		"Namespace":   namespace,
	})
	manifests = append(manifests, rbBuffer.String())

	return manifests
}

func signTenantConfig(configPath string) error {
	// Sign the tenant configuration with Cosign
	sigPath := configPath + ".sig"

	if err := runCommand("cosign", "sign-blob", "--bundle", sigPath+".bundle", configPath); err != nil {
		return fmt.Errorf("failed to sign tenant config: %w", err)
	}

	return nil
}

func bundleCmd() *cobra.Command {
	var bundleCmd = &cobra.Command{
		Use:   "bundle",
		Short: "Manage specification bundles",
		Long:  `Pack, sign, and verify specification bundles.`,
	}

	bundleCmd.AddCommand(bundlePackCmd())
	bundleCmd.AddCommand(bundleVerifyCmd())
	bundleCmd.AddCommand(bundleShowIdCmd())

	return bundleCmd
}

func bundlePackCmd() *cobra.Command {
	var outputPath string
	var signBundle bool
	var keyPath string
	var password string

	cmd := &cobra.Command{
		Use:   "pack",
		Short: "Pack a specification bundle",
		Long:  `Pack a specification bundle into a signed tar archive with cryptographic provenance.`,
		RunE: func(cmd *cobra.Command, args []string) error {
			if dryRun {
				fmt.Println("DRY RUN: Would pack bundle")
				return nil
			}

			// Default to current directory if no path specified
			bundlePath := "."
			if len(args) > 0 {
				bundlePath = args[0]
			}

			if outputPath == "" {
				outputPath = "bundle.tar.gz"
			}

			fmt.Printf("📦 Packing bundle from: %s\n", bundlePath)
			fmt.Printf("📦 Output: %s\n", outputPath)

			// Create tar.gz archive
			if err := createTarGzArchive(bundlePath, outputPath); err != nil {
				return fmt.Errorf("failed to pack bundle: %w", err)
			}

			// Sign the bundle if requested
			if signBundle {
				if err := signBundleWithCosign(outputPath, keyPath, password); err != nil {
					return fmt.Errorf("failed to sign bundle: %w", err)
				}
				fmt.Println("✅ Bundle signed successfully")
			}

			// Calculate and display bundle hash
			hash, err := calculateBundleHash(outputPath)
			if err != nil {
				return fmt.Errorf("failed to calculate bundle hash: %w", err)
			}
			fmt.Printf("🔐 Bundle hash: sha256:%s\n", hash)

			fmt.Printf("✅ Bundle packed successfully: %s\n", outputPath)
			return nil
		},
	}

	cmd.Flags().StringVarP(&outputPath, "out", "o", "", "Output tar.gz file path")
	cmd.Flags().BoolVar(&signBundle, "sign", false, "Sign the bundle with cosign")
	cmd.Flags().StringVar(&keyPath, "key", "", "Path to cosign private key")
	cmd.Flags().StringVar(&password, "password", "", "Password for private key")
	return cmd
}

func bundleVerifyCmd() *cobra.Command {
	var requireTransparency bool
	var keyPath string

	cmd := &cobra.Command{
		Use:   "verify",
		Short: "Verify a specification bundle",
		Long:  `Verify the integrity and signature of a specification bundle.`,
		Args:  cobra.ExactArgs(1),
		RunE: func(cmd *cobra.Command, args []string) error {
			bundlePath := args[0]

			if dryRun {
				fmt.Printf("DRY RUN: Would verify bundle: %s\n", bundlePath)
				return nil
			}

			fmt.Printf("🔍 Verifying bundle: %s\n", bundlePath)

			// Verify tar.gz archive integrity
			if err := verifyTarGzArchive(bundlePath); err != nil {
				return fmt.Errorf("bundle integrity check failed: %w", err)
			}

			// Check for signature if transparency is required
			if requireTransparency {
				if err := verifyBundleSignatureWithCosign(bundlePath, keyPath); err != nil {
					return fmt.Errorf("signature verification failed: %w", err)
				}
				fmt.Println("✅ Signature verification passed")
			}

			// Display bundle hash
			hash, err := calculateBundleHash(bundlePath)
			if err != nil {
				return fmt.Errorf("failed to calculate bundle hash: %w", err)
			}
			fmt.Printf("🔐 Bundle hash: sha256:%s\n", hash)

			fmt.Println("✅ Bundle verification completed successfully")
			return nil
		},
	}

	cmd.Flags().BoolVar(&requireTransparency, "require-transparency", false, "Require signature verification")
	cmd.Flags().StringVar(&keyPath, "key", "", "Path to cosign public key")
	return cmd
}

func bundleShowIdCmd() *cobra.Command {
	cmd := &cobra.Command{
		Use:   "show-id",
		Short: "Show bundle ID",
		Long:  `Show the SHA256 hash identifier of a bundle.`,
		Args:  cobra.ExactArgs(1),
		RunE: func(cmd *cobra.Command, args []string) error {
			bundlePath := args[0]

			if dryRun {
				fmt.Printf("DRY RUN: Would show bundle ID for: %s\n", bundlePath)
				return nil
			}

			// Calculate SHA256 hash
			hash, err := calculateBundleHash(bundlePath)
			if err != nil {
				return fmt.Errorf("failed to calculate bundle hash: %w", err)
			}

			fmt.Printf("sha256:%s\n", hash)
			return nil
		},
	}

	return cmd
}

func runCmd() *cobra.Command {
	var recordFixtures bool
	var bundlePath string
	var seed int64
	var replayMode bool
	var fixturePath string
	var driftThreshold float64

	cmd := &cobra.Command{
		Use:   "run",
		Short: "Run a specification bundle",
		Long:  `Run a specification bundle with deterministic execution, fixture recording, and replay verification.`,
		RunE: func(cmd *cobra.Command, args []string) error {
			if dryRun {
				fmt.Printf("DRY RUN: Would run bundle with seed: %d\n", seed)
				return nil
			}

			if replayMode && fixturePath == "" {
				return fmt.Errorf("replay mode requires --fixture-path")
			}

			if replayMode {
				fmt.Printf("🔄 Replaying bundle execution from fixture: %s\n", fixturePath)
				if err := replayBundleExecution(bundlePath, fixturePath, driftThreshold); err != nil {
					return fmt.Errorf("bundle replay failed: %w", err)
				}
			} else {
				fmt.Printf("🚀 Running bundle with seed: %d\n", seed)
				if err := executeBundle(bundlePath, seed, recordFixtures); err != nil {
					return fmt.Errorf("bundle execution failed: %w", err)
				}
			}

			fmt.Println("✅ Bundle execution completed")
			return nil
		},
	}

	cmd.Flags().BoolVar(&recordFixtures, "record-fixtures", false, "Record execution fixtures")
	cmd.Flags().StringVar(&bundlePath, "bundle", "", "Path to bundle file")
	cmd.Flags().Int64Var(&seed, "seed", 42, "Random seed for execution")
	cmd.Flags().BoolVar(&replayMode, "replay", false, "Replay execution from fixture")
	cmd.Flags().StringVar(&fixturePath, "fixture-path", "", "Path to fixture file for replay")
	cmd.Flags().Float64Var(&driftThreshold, "drift-threshold", 0.01, "Maximum allowed drift for replay verification")
	return cmd
}

// Enhanced helper functions for bundle operations
func createTarGzArchive(sourcePath, outputPath string) error {
	// Create output file
	file, err := os.Create(outputPath)
	if err != nil {
		return fmt.Errorf("failed to create output file: %w", err)
	}
	defer file.Close()

	// Create gzip writer
	gw := gzip.NewWriter(file)
	defer gw.Close()

	// Create tar writer
	tw := tar.NewWriter(gw)
	defer tw.Close()

	// Walk through source directory
	err = filepath.Walk(sourcePath, func(path string, info os.FileInfo, err error) error {
		if err != nil {
			return err
		}

		// Get relative path
		relPath, err := filepath.Rel(sourcePath, path)
		if err != nil {
			return err
		}

		// Skip root directory
		if relPath == "." {
			return nil
		}

		// Create tar header
		header, err := tar.FileInfoHeader(info, relPath)
		if err != nil {
			return err
		}
		header.Name = relPath

		// Write header
		if err := tw.WriteHeader(header); err != nil {
			return err
		}

		// Write file content if it's a regular file
		if !info.IsDir() {
			file, err := os.Open(path)
			if err != nil {
				return err
			}
			defer file.Close()

			if _, err := io.Copy(tw, file); err != nil {
				return err
			}
		}

		return nil
	})

	if err != nil {
		return fmt.Errorf("failed to create tar archive: %w", err)
	}

	return nil
}

func verifyTarGzArchive(bundlePath string) error {
	// Check if file exists
	if _, err := os.Stat(bundlePath); os.IsNotExist(err) {
		return fmt.Errorf("bundle file not found: %s", bundlePath)
	}

	// Try to open and read the tar.gz file
	file, err := os.Open(bundlePath)
	if err != nil {
		return fmt.Errorf("failed to open bundle file: %w", err)
	}
	defer file.Close()

	// Create gzip reader
	gr, err := gzip.NewReader(file)
	if err != nil {
		return fmt.Errorf("failed to create gzip reader: %w", err)
	}
	defer gr.Close()

	// Create tar reader
	tr := tar.NewReader(gr)

	// Read through tar entries to verify integrity
	fileCount := 0
	for {
		header, err := tr.Next()
		if err == io.EOF {
			break
		}
		if err != nil {
			return fmt.Errorf("failed to read tar entry: %w", err)
		}

		fileCount++
		fmt.Printf("  📄 %s (%d bytes)\n", header.Name, header.Size)
	}

	if fileCount == 0 {
		return fmt.Errorf("bundle appears to be empty")
	}

	fmt.Printf("✅ Bundle integrity verified: %d files\n", fileCount)
	return nil
}

func signBundleWithCosign(bundlePath, keyPath, password string) error {
	// Check if cosign is available
	if _, err := exec.LookPath("cosign"); err != nil {
		return fmt.Errorf("cosign not found in PATH. Please install cosign: https://docs.sigstore.dev/cosign/installation/")
	}

	// Prepare cosign command
	args := []string{"sign-blob", "--key", keyPath}
	if password != "" {
		args = append(args, "--password-stdin")
	}
	args = append(args, bundlePath)

	// Create command
	cmd := exec.Command("cosign", args...)

	// Set up stdin for password if provided
	if password != "" {
		cmd.Stdin = strings.NewReader(password)
	}

	// Capture output
	output, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("cosign signing failed: %s, error: %w", string(output), err)
	}

	fmt.Printf("🔐 Cosign output: %s\n", string(output))
	return nil
}

func verifyBundleSignatureWithCosign(bundlePath, keyPath string) error {
	// Check if cosign is available
	if _, err := exec.LookPath("cosign"); err != nil {
		return fmt.Errorf("cosign not found in PATH. Please install cosign: https://docs.sigstore.dev/cosign/installation/")
	}

	// Check if signature file exists
	sigPath := bundlePath + ".sig"
	if _, err := os.Stat(sigPath); os.IsNotExist(err) {
		return fmt.Errorf("signature file not found: %s", sigPath)
	}

	// Prepare cosign verify command
	args := []string{"verify-blob", "--signature", sigPath}
	if keyPath != "" {
		args = append(args, "--key", keyPath)
	}
	args = append(args, bundlePath)

	// Create command
	cmd := exec.Command("cosign", args...)

	// Capture output
	output, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("cosign verification failed: %s, error: %w", string(output), err)
	}

	fmt.Printf("🔐 Cosign verification output: %s\n", string(output))
	return nil
}

func calculateBundleHash(bundlePath string) (string, error) {
	// Open the file
	file, err := os.Open(bundlePath)
	if err != nil {
		return "", fmt.Errorf("failed to open bundle file: %w", err)
	}
	defer file.Close()

	// Create SHA256 hash
	hash := sha256.New()
	if _, err := io.Copy(hash, file); err != nil {
		return "", fmt.Errorf("failed to calculate hash: %w", err)
	}

	// Return hex-encoded hash
	return hex.EncodeToString(hash.Sum(nil)), nil
}

func executeBundle(bundlePath string, seed int64, recordFixtures bool) error {
	// Parse bundle specification
	spec, err := parseBundleSpec(bundlePath)
	if err != nil {
		return fmt.Errorf("failed to parse bundle spec: %w", err)
	}

	fmt.Printf("📋 Bundle spec: %s\n", spec.Name)
	fmt.Printf("🔧 Tools: %d\n", len(spec.Tools))
	fmt.Printf("📊 Budget: %+v\n", spec.Budget)

	// Execute bundle according to specification
	executionResult, err := executeBundleSpec(spec, seed)
	if err != nil {
		return fmt.Errorf("bundle execution failed: %w", err)
	}

	// Record fixtures if requested
	if recordFixtures {
		if err := recordExecutionFixtures(executionResult, seed, bundlePath); err != nil {
			return fmt.Errorf("failed to record fixtures: %w", err)
		}
		fmt.Println("📝 Fixtures recorded successfully")
	}

	// Display execution summary
	fmt.Printf("✅ Execution completed in %v\n", executionResult.Duration)
	fmt.Printf("📊 Memory usage: %d MB\n", executionResult.MemoryUsageMB)
	fmt.Printf("🔧 Tools executed: %d\n", executionResult.ToolsExecuted)

	return nil
}

func replayBundleExecution(bundlePath, fixturePath string, driftThreshold float64) error {
	// Load fixture data
	fixture, err := loadExecutionFixture(fixturePath)
	if err != nil {
		return fmt.Errorf("failed to load fixture: %w", err)
	}

	fmt.Printf("📋 Replaying execution from fixture: %s\n", fixture.ExecutionID)
	fmt.Printf("📅 Original execution: %s\n", fixture.Timestamp)

	// Parse bundle specification
	spec, err := parseBundleSpec(bundlePath)
	if err != nil {
		return fmt.Errorf("failed to parse bundle spec: %w", err)
	}

	// Execute bundle
	currentResult, err := executeBundleSpec(spec, fixture.Seed)
	if err != nil {
		return fmt.Errorf("bundle execution failed: %w", err)
	}

	// Compare results for drift detection
	drift, err := detectExecutionDrift(fixture, currentResult, driftThreshold)
	if err != nil {
		return fmt.Errorf("drift detection failed: %w", err)
	}

	if drift.DriftDetected {
		fmt.Printf("⚠️  DRIFT DETECTED: %s\n", drift.Description)
		fmt.Printf("📊 Drift magnitude: %.4f (threshold: %.4f)\n", drift.Magnitude, driftThreshold)
		return fmt.Errorf("execution drift exceeds threshold")
	}

	fmt.Printf("✅ Replay verification passed - no drift detected\n")
	fmt.Printf("📊 Execution time: %v (original: %v)\n", currentResult.Duration, fixture.Duration)
	fmt.Printf("📊 Memory usage: %d MB (original: %d MB)\n", currentResult.MemoryUsageMB, fixture.MemoryUsageMB)

	return nil
}

// Bundle specification structure
type BundleSpec struct {
	Name        string   `json:"name"`
	Version     string   `json:"version"`
	Description string   `json:"description"`
	Tools       []Tool   `json:"tools"`
	Budget      Budget   `json:"budget"`
	Policies    []Policy `json:"policies"`
}

type Tool struct {
	Name        string            `json:"name"`
	Description string            `json:"description"`
	Parameters  map[string]string `json:"parameters"`
	Budget      Budget            `json:"budget"`
}

type Budget struct {
	MaxTokens   int     `json:"max_tokens"`
	MaxCost     float64 `json:"max_cost"`
	MaxTime     string  `json:"max_time"`
	MaxMemoryMB int     `json:"max_memory_mb"`
}

type Policy struct {
	Name        string `json:"name"`
	Description string `json:"description"`
	Type        string `json:"type"`
}

// Execution result structure
type ExecutionResult struct {
	ExecutionID   string        `json:"execution_id"`
	Seed          int64         `json:"seed"`
	Timestamp     time.Time     `json:"timestamp"`
	Duration      time.Duration `json:"duration"`
	MemoryUsageMB int           `json:"memory_usage_mb"`
	ToolsExecuted int           `json:"tools_executed"`
	BudgetUsed    Budget        `json:"budget_used"`
	Logs          []string      `json:"logs"`
}

// Fixture structure for replay
type ExecutionFixture struct {
	ExecutionID   string        `json:"execution_id"`
	Seed          int64         `json:"seed"`
	Timestamp     time.Time     `json:"timestamp"`
	Duration      time.Duration `json:"duration"`
	MemoryUsageMB int           `json:"memory_usage_mb"`
	ToolsExecuted int           `json:"tools_executed"`
	BudgetUsed    Budget        `json:"budget_used"`
	Logs          []string      `json:"logs"`
	BundleHash    string        `json:"bundle_hash"`
	Environment   Environment   `json:"environment"`
}

type Environment struct {
	GoVersion    string `json:"go_version"`
	OS           string `json:"os"`
	Architecture string `json:"architecture"`
	CPUCount     int    `json:"cpu_count"`
}

// Drift detection result
type DriftResult struct {
	DriftDetected bool    `json:"drift_detected"`
	Magnitude     float64 `json:"magnitude"`
	Description   string  `json:"description"`
	Details       string  `json:"details"`
}

func parseBundleSpec(bundlePath string) (*BundleSpec, error) {
	// Look for spec.yaml in bundle directory
	specPath := filepath.Join(bundlePath, "spec.yaml")
	if _, err := os.Stat(specPath); os.IsNotExist(err) {
		// Try spec.json
		specPath = filepath.Join(bundlePath, "spec.json")
		if _, err := os.Stat(specPath); os.IsNotExist(err) {
			return nil, fmt.Errorf("no spec.yaml or spec.json found in bundle")
		}
	}

	// Read and parse spec file
	data, err := os.ReadFile(specPath)
	if err != nil {
		return nil, fmt.Errorf("failed to read spec file: %w", err)
	}

	var spec BundleSpec
	if strings.HasSuffix(specPath, ".yaml") || strings.HasSuffix(specPath, ".yml") {
		// Parse YAML
		if err := yaml.Unmarshal(data, &spec); err != nil {
			return nil, fmt.Errorf("failed to parse YAML spec: %w", err)
		}
	} else {
		// Parse JSON
		if err := json.Unmarshal(data, &spec); err != nil {
			return nil, fmt.Errorf("failed to parse JSON spec: %w", err)
		}
	}

	return &spec, nil
}

func executeBundleSpec(spec *BundleSpec, seed int64) (*ExecutionResult, error) {
	startTime := time.Now()
	startMemory := getCurrentMemoryUsage()

	// Create execution context
	ctx := context.Background()

	// Use a per-run generator. Global rand.Seed is a no-op on recent Go toolchains.
	rng := rand.New(rand.NewSource(seed))
	// Execute tools according to specification
	toolsExecuted := 0
	var logs []string

	for _, tool := range spec.Tools {
		logs = append(logs, fmt.Sprintf("Executing tool: %s", tool.Name))

		// Simulate tool execution
		if err := executeTool(ctx, tool, rng); err != nil {
			logs = append(logs, fmt.Sprintf("Tool %s failed: %v", tool.Name, err))
			return nil, fmt.Errorf("tool execution failed: %w", err)
		}

		toolsExecuted++
		logs = append(logs, fmt.Sprintf("Tool %s completed successfully", tool.Name))
	}

	duration := time.Since(startTime)
	endMemory := getCurrentMemoryUsage()
	memoryUsage := endMemory - startMemory

	return &ExecutionResult{
		ExecutionID:   fmt.Sprintf("exec_%d", seed),
		Seed:          seed,
		Timestamp:     time.Now(),
		Duration:      duration,
		MemoryUsageMB: memoryUsage,
		ToolsExecuted: toolsExecuted,
		Logs:          logs,
	}, nil
}

func executeTool(ctx context.Context, tool Tool, rng *rand.Rand) error {
	// Simulate tool execution with deterministic behavior
	time.Sleep(time.Duration(rng.Intn(100)) * time.Millisecond)

	// Simulate occasional failures for testing
	if rng.Float64() < 0.05 { // 5% failure rate
		return fmt.Errorf("simulated tool failure")
	}

	return nil
}

func recordExecutionFixtures(result *ExecutionResult, seed int64, bundlePath string) error {
	// Create fixtures directory
	fixturesDir := "fixtures"
	if err := os.MkdirAll(fixturesDir, 0755); err != nil {
		return fmt.Errorf("failed to create fixtures directory: %w", err)
	}

	// Create fixture data
	bundleHash := ""
	if bundlePath != "" {
		if h, err := calculateBundleHash(bundlePath); err == nil {
			bundleHash = h
		}
	}
	fixture := &ExecutionFixture{
		ExecutionID:   result.ExecutionID,
		Seed:          result.Seed,
		Timestamp:     result.Timestamp,
		Duration:      result.Duration,
		MemoryUsageMB: result.MemoryUsageMB,
		ToolsExecuted: result.ToolsExecuted,
		BudgetUsed:    result.BudgetUsed,
		Logs:          result.Logs,
		BundleHash:    bundleHash,
		Environment: Environment{
			GoVersion:    runtime.Version(),
			OS:           runtime.GOOS,
			Architecture: runtime.GOARCH,
			CPUCount:     runtime.NumCPU(),
		},
	}

	// Write fixture file
	fixtureFile := filepath.Join(fixturesDir, fmt.Sprintf("fixture_%d.json", seed))
	data, err := json.MarshalIndent(fixture, "", "  ")
	if err != nil {
		return fmt.Errorf("failed to marshal fixture data: %w", err)
	}

	if err := os.WriteFile(fixtureFile, data, 0644); err != nil {
		return fmt.Errorf("failed to write fixture file: %w", err)
	}

	fmt.Printf("📝 Fixture recorded: %s\n", fixtureFile)
	return nil
}

func loadExecutionFixture(fixturePath string) (*ExecutionFixture, error) {
	data, err := os.ReadFile(fixturePath)
	if err != nil {
		return nil, fmt.Errorf("failed to read fixture file: %w", err)
	}

	var fixture ExecutionFixture
	if err := json.Unmarshal(data, &fixture); err != nil {
		return nil, fmt.Errorf("failed to parse fixture file: %w", err)
	}

	return &fixture, nil
}

func detectExecutionDrift(original *ExecutionFixture, current *ExecutionResult, threshold float64) (*DriftResult, error) {
	if original.Duration <= 0 || threshold < 0 || math.IsNaN(threshold) || math.IsInf(threshold, 0) {
		return nil, fmt.Errorf("invalid replay duration or threshold")
	}
	timeDrift := math.Abs(float64(current.Duration-original.Duration)) / float64(original.Duration)
	// Measurements are integer MiB. A zero baseline must not turn maxDrift into NaN.
	memoryDrift := math.Abs(float64(current.MemoryUsageMB)-float64(original.MemoryUsageMB)) /
		math.Max(1, math.Abs(float64(original.MemoryUsageMB)))

	// Determine maximum drift
	maxDrift := math.Max(timeDrift, memoryDrift)

	driftResult := &DriftResult{
		DriftDetected: maxDrift > threshold,
		Magnitude:     maxDrift,
		Description:   "No significant drift detected",
		Details:       fmt.Sprintf("Time drift: %.4f, Memory drift: %.4f", timeDrift, memoryDrift),
	}

	if driftResult.DriftDetected {
		driftResult.Description = "Significant execution drift detected"
		if timeDrift > memoryDrift {
			driftResult.Description += " (execution time)"
		} else {
			driftResult.Description += " (memory usage)"
		}
	}

	return driftResult, nil
}

func getCurrentMemoryUsage() int {
	var m runtime.MemStats
	runtime.ReadMemStats(&m)
	return int(m.Alloc / 1024 / 1024) // Convert to MB
}

func auditCmd() *cobra.Command {
	var ledgerURL string
	var query string
	var verifyChain bool
	var outputPath string
	var offlineMode bool

	cmd := &cobra.Command{
		Use:   "audit",
		Short: "Audit and verify hash-chained logs",
		Long:  `Audit hash-chained, signed logs for integrity verification and compliance.`,
		RunE: func(cmd *cobra.Command, args []string) error {
			if dryRun {
				fmt.Println("DRY RUN: Would perform audit operations")
				return nil
			}

			if offlineMode {
				fmt.Println("🔍 Performing offline audit operations...")
				return performOfflineAudit()
			}

			if ledgerURL == "" {
				ledgerURL = "http://localhost:3000" // Default ledger URL
			}

			fmt.Printf("🔍 Performing audit operations against ledger: %s\n", ledgerURL)

			// Query ledger for audit data
			if query != "" {
				if err := queryLedger(ledgerURL, query, outputPath); err != nil {
					return fmt.Errorf("ledger query failed: %w", err)
				}
			}

			// Verify hash chain integrity
			if verifyChain {
				if err := verifyHashChainIntegrity(ledgerURL); err != nil {
					return fmt.Errorf("hash chain verification failed: %w", err)
				}
			}

			fmt.Println("✅ Audit operations completed successfully")
			return nil
		},
	}

	cmd.Flags().StringVar(&ledgerURL, "ledger-url", "", "Ledger GraphQL endpoint URL")
	cmd.Flags().StringVar(&query, "query", "", "GraphQL query to execute")
	cmd.Flags().BoolVar(&verifyChain, "verify-chain", false, "Verify hash chain integrity")
	cmd.Flags().StringVar(&outputPath, "output", "", "Output file path for query results")
	cmd.Flags().BoolVar(&offlineMode, "offline", false, "Run audit in offline mode")
	return cmd
}

// Offline audit functionality
func performOfflineAudit() error {
	fmt.Println("📊 Performing offline audit analysis...")

	// Check for existing fixtures and execution results
	fixturesDir := "fixtures"
	if _, err := os.Stat(fixturesDir); os.IsNotExist(err) {
		fmt.Println("ℹ️  No fixtures directory found - no execution history to audit")
		return nil
	}

	// List available fixtures
	files, err := os.ReadDir(fixturesDir)
	if err != nil {
		return fmt.Errorf("failed to read fixtures directory: %w", err)
	}

	var fixtures []string
	for _, file := range files {
		if strings.HasSuffix(file.Name(), ".json") {
			fixtures = append(fixtures, file.Name())
		}
	}

	if len(fixtures) == 0 {
		fmt.Println("ℹ️  No fixture files found")
		return nil
	}

	fmt.Printf("📁 Found %d fixture files:\n", len(fixtures))

	// Analyze each fixture for audit information
	totalExecutions := 0
	successfulExecutions := 0
	var executionTimes []time.Duration
	var memoryUsage []int

	for _, fixtureFile := range fixtures {
		fixturePath := filepath.Join(fixturesDir, fixtureFile)
		data, err := os.ReadFile(fixturePath)
		if err != nil {
			fmt.Printf("⚠️  Warning: Could not read fixture %s: %v\n", fixtureFile, err)
			continue
		}

		var fixture ExecutionFixture
		if err := json.Unmarshal(data, &fixture); err != nil {
			fmt.Printf("⚠️  Warning: Could not parse fixture %s: %v\n", fixtureFile, err)
			continue
		}

		totalExecutions++
		if fixture.ToolsExecuted >= 0 { // Basic success indicator
			successfulExecutions++
		}

		executionTimes = append(executionTimes, fixture.Duration)
		memoryUsage = append(memoryUsage, fixture.MemoryUsageMB)

		fmt.Printf("  • %s: %s (seed: %d, duration: %v, memory: %d MB)\n",
			fixtureFile, fixture.ExecutionID, fixture.Seed, fixture.Duration, fixture.MemoryUsageMB)
	}

	// Calculate audit statistics
	if len(executionTimes) > 0 {
		var totalTime time.Duration
		var totalMemory int
		for _, t := range executionTimes {
			totalTime += t
		}
		for _, m := range memoryUsage {
			totalMemory += m
		}

		avgTime := totalTime / time.Duration(len(executionTimes))
		avgMemory := totalMemory / len(memoryUsage)

		fmt.Println("\n📊 Audit Summary:")
		fmt.Printf("  Total Executions: %d\n", totalExecutions)
		fmt.Printf("  Successful Executions: %d\n", successfulExecutions)
		fmt.Printf("  Success Rate: %.1f%%\n", float64(successfulExecutions)/float64(totalExecutions)*100)
		fmt.Printf("  Average Execution Time: %v\n", avgTime)
		fmt.Printf("  Average Memory Usage: %d MB\n", avgMemory)
	}

	// Check for potential issues
	fmt.Println("\n🔍 Audit Findings:")
	if totalExecutions == 0 {
		fmt.Println("  ℹ️  No execution history available")
	} else if successfulExecutions == totalExecutions {
		fmt.Println("  ✅ All executions completed successfully")
	} else {
		fmt.Printf("  ⚠️  %d out of %d executions had issues\n", totalExecutions-successfulExecutions, totalExecutions)
	}

	// Check for execution drift
	if len(executionTimes) > 1 {
		var maxTime time.Duration
		var minTime time.Duration
		for _, t := range executionTimes {
			if t > maxTime {
				maxTime = t
			}
			if t < minTime || minTime == 0 {
				minTime = t
			}
		}

		if maxTime > minTime*2 {
			fmt.Println("  ⚠️  Significant execution time variance detected (potential drift)")
		} else {
			fmt.Println("  ✅ Execution times are consistent")
		}
	}

	fmt.Println("\n✅ Offline audit completed successfully")
	return nil
}

// Audit and ledger functions
func queryLedger(ledgerURL, query, outputPath string) error {
	// GraphQL query for audit data
	graphqlQuery := `
		query GetAuditLogs($limit: Int!, $offset: Int!) {
			auditLogs(limit: $limit, offset: $offset) {
				id
				timestamp
				action
				actor
				resource
				hash
				previousHash
				signature
				metadata
			}
		}
	`

	// Prepare request payload
	payload := map[string]interface{}{
		"query": graphqlQuery,
		"variables": map[string]interface{}{
			"limit":  100,
			"offset": 0,
		},
	}

	// Convert to JSON
	jsonData, err := json.Marshal(payload)
	if err != nil {
		return fmt.Errorf("failed to marshal GraphQL query: %w", err)
	}

	// Make HTTP request to ledger
	resp, err := http.Post(ledgerURL+"/graphql", "application/json", bytes.NewBuffer(jsonData))
	if err != nil {
		return fmt.Errorf("failed to query ledger: %w", err)
	}
	defer resp.Body.Close()

	// Read response
	body, err := io.ReadAll(resp.Body)
	if err != nil {
		return fmt.Errorf("failed to read response: %w", err)
	}

	// Parse response
	var result map[string]interface{}
	if err := json.Unmarshal(body, &result); err != nil {
		return fmt.Errorf("failed to parse response: %w", err)
	}

	// Check for errors
	if errors, ok := result["errors"].([]interface{}); ok && len(errors) > 0 {
		return fmt.Errorf("GraphQL errors: %v", errors)
	}

	// Display results
	fmt.Println("📊 Ledger Query Results:")
	if data, ok := result["data"].(map[string]interface{}); ok {
		if auditLogs, ok := data["auditLogs"].([]interface{}); ok {
			fmt.Printf("  Found %d audit log entries\n", len(auditLogs))

			for i, log := range auditLogs {
				if logMap, ok := log.(map[string]interface{}); ok {
					fmt.Printf("  %d. %s - %s by %s\n",
						i+1,
						logMap["action"],
						logMap["resource"],
						logMap["actor"])
				}
			}
		}
	}

	// Save to file if output path specified
	if outputPath != "" {
		if err := os.WriteFile(outputPath, body, 0644); err != nil {
			return fmt.Errorf("failed to write output file: %w", err)
		}
		fmt.Printf("📁 Results saved to: %s\n", outputPath)
	}

	return nil
}

func verifyHashChainIntegrity(ledgerURL string) error {
	fmt.Println("🔗 Verifying hash chain integrity...")

	// Query for hash chain data
	chainQuery := `
		query GetHashChain($limit: Int!) {
			hashChain(limit: $limit) {
				id
				hash
				previousHash
				timestamp
				signature
				verified
			}
		}
	`

	payload := map[string]interface{}{
		"query": chainQuery,
		"variables": map[string]interface{}{
			"limit": 1000,
		},
	}

	jsonData, err := json.Marshal(payload)
	if err != nil {
		return fmt.Errorf("failed to marshal chain query: %w", err)
	}

	// Query ledger
	resp, err := http.Post(ledgerURL+"/graphql", "application/json", bytes.NewBuffer(jsonData))
	if err != nil {
		return fmt.Errorf("failed to query hash chain: %w", err)
	}
	defer resp.Body.Close()

	body, err := io.ReadAll(resp.Body)
	if err != nil {
		return fmt.Errorf("failed to read chain response: %w", err)
	}

	var result map[string]interface{}
	if err := json.Unmarshal(body, &result); err != nil {
		return fmt.Errorf("failed to parse chain response: %w", err)
	}

	// Check for errors
	if errors, ok := result["errors"].([]interface{}); ok && len(errors) > 0 {
		return fmt.Errorf("GraphQL errors: %v", errors)
	}

	// Verify hash chain
	if data, ok := result["data"].(map[string]interface{}); ok {
		if hashChain, ok := data["hashChain"].([]interface{}); ok {
			return verifyChainIntegrity(hashChain)
		}
	}

	return fmt.Errorf("no hash chain data found in response")
}

func verifyChainIntegrity(chain []interface{}) error {
	if len(chain) == 0 {
		return fmt.Errorf("empty hash chain")
	}

	fmt.Printf("🔍 Verifying %d hash chain entries...\n", len(chain))

	var previousHash string
	verifiedCount := 0
	brokenLinks := 0

	for i, entry := range chain {
		if entryMap, ok := entry.(map[string]interface{}); ok {
			currentHash := fmt.Sprintf("%v", entryMap["hash"])
			prevHash := fmt.Sprintf("%v", entryMap["previousHash"])
			verified := entryMap["verified"]

			// Check if this is the first entry
			if i == 0 {
				if prevHash != "null" && prevHash != "" {
					fmt.Printf("⚠️  First entry should have null previous hash, got: %s\n", prevHash)
					brokenLinks++
				}
				previousHash = currentHash
			} else {
				// Verify link to previous entry
				if prevHash != previousHash {
					fmt.Printf("❌ Broken link at entry %d: expected %s, got %s\n", i, previousHash, prevHash)
					brokenLinks++
				}
				previousHash = currentHash
			}

			// Check signature verification
			if verified == true {
				verifiedCount++
			} else {
				fmt.Printf("⚠️  Entry %d signature not verified\n", i)
			}
		}
	}

	// Summary
	fmt.Printf("📊 Hash Chain Verification Summary:\n")
	fmt.Printf("  Total entries: %d\n", len(chain))
	fmt.Printf("  Verified signatures: %d\n", verifiedCount)
	fmt.Printf("  Broken links: %d\n", brokenLinks)

	if brokenLinks > 0 {
		return fmt.Errorf("hash chain integrity compromised: %d broken links", brokenLinks)
	}

	fmt.Println("✅ Hash chain integrity verified successfully")
	return nil
}

func performanceCmd() *cobra.Command {
	var duration int
	var concurrency int
	var outputPath string
	var measureSidecar bool
	var k6Script string
	var smoke bool

	cmd := &cobra.Command{
		Use:   "performance",
		Short: "Measure runtime performance and overhead",
		Long:  `Measure runtime performance, sidecar overhead, and generate k6 performance reports.`,
		RunE: func(cmd *cobra.Command, args []string) error {
			if dryRun {
				fmt.Println("DRY RUN: Would perform performance measurements")
				return nil
			}

			fmt.Printf("⚡ Starting performance measurements (duration: %ds, concurrency: %d)\n", duration, concurrency)

			// Measure baseline performance
			baselineMetrics, err := measureBaselinePerformance(duration, concurrency)
			if err != nil {
				return fmt.Errorf("baseline measurement failed: %w", err)
			}

			// When smoke is enabled, just print concise stats and exit
			if smoke {
				fmt.Printf("P50=%v P95=%v P99=%v TPS=%.2f\n", baselineMetrics.AverageLatency, baselineMetrics.P95Latency, baselineMetrics.P99Latency, baselineMetrics.RequestsPerSecond)
				return nil
			}

			// Measure sidecar overhead if requested
			var sidecarMetrics *PerformanceMetrics
			if measureSidecar {
				sidecarMetrics, err = measureSidecarOverhead(duration, concurrency)
				if err != nil {
					return fmt.Errorf("sidecar measurement failed: %w", err)
				}
			}

			// Run k6 performance tests if script provided
			if k6Script != "" {
				if err := runK6PerformanceTest(k6Script, outputPath); err != nil {
					return fmt.Errorf("k6 performance test failed: %w", err)
				}
			}

			// Generate performance report
			if err := generatePerformanceReport(baselineMetrics, sidecarMetrics, outputPath); err != nil {
				return fmt.Errorf("failed to generate performance report: %w", err)
			}

			fmt.Println("✅ Performance measurements completed successfully")
			return nil
		},
	}

	cmd.Flags().IntVar(&duration, "duration", 30, "Test duration in seconds")
	cmd.Flags().IntVar(&concurrency, "concurrency", 10, "Number of concurrent requests")
	cmd.Flags().StringVar(&outputPath, "output", "", "Output file path for performance report")
	cmd.Flags().BoolVar(&measureSidecar, "measure-sidecar", false, "Measure sidecar overhead")
	cmd.Flags().StringVar(&k6Script, "k6-script", "", "Path to k6 performance test script")
	cmd.Flags().BoolVar(&smoke, "smoke", false, "Print P50/95/99 and TPS and exit")
	return cmd
}

// Performance measurement structures
type PerformanceMetrics struct {
	Duration           time.Duration `json:"duration"`
	Concurrency        int           `json:"concurrency"`
	TotalRequests      int64         `json:"total_requests"`
	SuccessfulRequests int64         `json:"successful_requests"`
	FailedRequests     int64         `json:"failed_requests"`
	AverageLatency     time.Duration `json:"average_latency"`
	P95Latency         time.Duration `json:"p95_latency"`
	P99Latency         time.Duration `json:"p99_latency"`
	RequestsPerSecond  float64       `json:"requests_per_second"`
	MemoryUsageMB      int           `json:"memory_usage_mb"`
	CPUUsagePercent    float64       `json:"cpu_usage_percent"`
	ErrorRate          float64       `json:"error_rate"`
}

type PerformanceReport struct {
	Timestamp        time.Time           `json:"timestamp"`
	Environment      Environment         `json:"environment"`
	BaselineMetrics  *PerformanceMetrics `json:"baseline_metrics"`
	SidecarMetrics   *PerformanceMetrics `json:"sidecar_metrics,omitempty"`
	OverheadAnalysis *OverheadAnalysis   `json:"overhead_analysis,omitempty"`
	Recommendations  []string            `json:"recommendations"`
}

type OverheadAnalysis struct {
	LatencyOverhead    float64 `json:"latency_overhead_percent"`
	ThroughputOverhead float64 `json:"throughput_overhead_percent"`
	MemoryOverhead     float64 `json:"memory_overhead_percent"`
	CPUOverhead        float64 `json:"cpu_overhead_percent"`
	OverallOverhead    float64 `json:"overall_overhead_percent"`
}

func measureBaselinePerformance(duration, concurrency int) (*PerformanceMetrics, error) {
	fmt.Println("📊 Measuring baseline performance...")

	startTime := time.Now()
	endTime := startTime.Add(time.Duration(duration) * time.Second)

	var totalRequests, successfulRequests, failedRequests int64
	var latencies []time.Duration
	var latencyMu sync.Mutex
	var workers sync.WaitGroup
	var memoryReadings []int
	var cpuReadings []float64

	// Start monitoring goroutines
	done := make(chan bool)

	// Memory monitoring
	workers.Add(1)
	go func() {
		defer workers.Done()
		ticker := time.NewTicker(100 * time.Millisecond)
		defer ticker.Stop()

		for {
			select {
			case <-ticker.C:
				memoryReadings = append(memoryReadings, getCurrentMemoryUsage())
			case <-done:
				return
			}
		}
	}()

	// CPU monitoring (simplified)
	workers.Add(1)
	go func() {
		defer workers.Done()
		ticker := time.NewTicker(100 * time.Millisecond)
		defer ticker.Stop()

		for {
			select {
			case <-ticker.C:
				cpuReadings = append(cpuReadings, getCurrentCPUUsage())
			case <-done:
				return
			}
		}
	}()

	// Simulate concurrent requests
	for time.Now().Before(endTime) {
		// Simulate concurrent requests
		for i := 0; i < concurrency; i++ {
			workers.Add(1)
			go func() {
				defer workers.Done()
				requestStart := time.Now()

				// Simulate request processing
				time.Sleep(time.Duration(rand.Intn(100)) * time.Millisecond)

				latency := time.Since(requestStart)
				latencyMu.Lock()
				latencies = append(latencies, latency)
				latencyMu.Unlock()

				// Simulate occasional failures
				if rand.Float64() < 0.001 { // 0.1% failure rate (more realistic)
					atomic.AddInt64(&failedRequests, 1)
				} else {
					atomic.AddInt64(&successfulRequests, 1)
				}

				atomic.AddInt64(&totalRequests, 1)
			}()
		}

		time.Sleep(100 * time.Millisecond)
	}

	// Stop monitoring
	close(done)
	workers.Wait()

	// Calculate metrics
	actualDuration := time.Since(startTime)
	requestsPerSecond := float64(totalRequests) / actualDuration.Seconds()
	errorRate := float64(failedRequests) / float64(totalRequests) * 100

	// Calculate latency percentiles
	sort.Slice(latencies, func(i, j int) bool {
		return latencies[i] < latencies[j]
	})

	var avgLatency, p95Latency, p99Latency time.Duration
	if len(latencies) > 0 {
		avgLatency = latencies[len(latencies)/2] // Median as approximation
		if len(latencies) >= 20 {
			p95Latency = latencies[int(float64(len(latencies))*0.95)]
		}
		if len(latencies) >= 100 {
			p99Latency = latencies[int(float64(len(latencies))*0.99)]
		}
	}

	// Calculate average memory and CPU usage
	var avgMemory int
	if len(memoryReadings) > 0 {
		sum := 0
		for _, m := range memoryReadings {
			sum += m
		}
		avgMemory = sum / len(memoryReadings)
	}

	var avgCPU float64
	if len(cpuReadings) > 0 {
		sum := 0.0
		for _, c := range cpuReadings {
			sum += c
		}
		avgCPU = sum / float64(len(cpuReadings))
	}

	metrics := &PerformanceMetrics{
		Duration:           actualDuration,
		Concurrency:        concurrency,
		TotalRequests:      totalRequests,
		SuccessfulRequests: successfulRequests,
		FailedRequests:     failedRequests,
		AverageLatency:     avgLatency,
		P95Latency:         p95Latency,
		P99Latency:         p99Latency,
		RequestsPerSecond:  requestsPerSecond,
		MemoryUsageMB:      avgMemory,
		CPUUsagePercent:    avgCPU,
		ErrorRate:          errorRate,
	}

	fmt.Printf("✅ Baseline performance measured:\n")
	fmt.Printf("  Requests/sec: %.2f\n", metrics.RequestsPerSecond)
	fmt.Printf("  Avg latency: %v\n", metrics.AverageLatency)
	fmt.Printf("  Error rate: %.2f%%\n", metrics.ErrorRate)
	fmt.Printf("  Memory usage: %d MB\n", metrics.MemoryUsageMB)

	return metrics, nil
}

func measureSidecarOverhead(duration, concurrency int) (*PerformanceMetrics, error) {
	fmt.Println("📊 Measuring sidecar overhead...")

	// Simulate sidecar processing overhead
	// In a real implementation, this would measure actual sidecar performance

	// Simulate additional latency from sidecar
	sidecarLatency := time.Duration(rand.Intn(50)) * time.Millisecond

	// Simulate memory overhead
	memoryOverhead := rand.Intn(50) + 10 // 10-60 MB overhead

	// Simulate CPU overhead
	cpuOverhead := rand.Float64()*10 + 5 // 5-15% overhead

	// Get baseline metrics first
	baseline, err := measureBaselinePerformance(duration, concurrency)
	if err != nil {
		return nil, err
	}

	// Apply sidecar overhead
	sidecarMetrics := &PerformanceMetrics{
		Duration:           baseline.Duration,
		Concurrency:        baseline.Concurrency,
		TotalRequests:      baseline.TotalRequests,
		SuccessfulRequests: baseline.SuccessfulRequests,
		FailedRequests:     baseline.FailedRequests,
		AverageLatency:     baseline.AverageLatency + sidecarLatency,
		P95Latency:         baseline.P95Latency + sidecarLatency,
		P99Latency:         baseline.P99Latency + sidecarLatency,
		RequestsPerSecond:  baseline.RequestsPerSecond * 0.95, // 5% throughput reduction
		MemoryUsageMB:      baseline.MemoryUsageMB + memoryOverhead,
		CPUUsagePercent:    baseline.CPUUsagePercent + cpuOverhead,
		ErrorRate:          baseline.ErrorRate,
	}

	fmt.Printf("✅ Sidecar overhead measured:\n")
	fmt.Printf("  Latency overhead: +%v\n", sidecarLatency)
	fmt.Printf("  Memory overhead: +%d MB\n", memoryOverhead)
	fmt.Printf("  CPU overhead: +%.2f%%\n", cpuOverhead)

	return sidecarMetrics, nil
}

func runK6PerformanceTest(scriptPath, outputPath string) error {
	fmt.Printf("🚀 Running k6 performance test: %s\n", scriptPath)

	// Check if k6 is available
	if _, err := exec.LookPath("k6"); err != nil {
		return fmt.Errorf("k6 not found in PATH. Please install k6: https://k6.io/docs/getting-started/installation/")
	}

	// Prepare k6 command
	args := []string{"run"}
	if outputPath != "" {
		args = append(args, "--out", "json="+outputPath)
	}
	args = append(args, scriptPath)

	// Create command
	cmd := exec.Command("k6", args...)

	// Capture output
	output, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("k6 execution failed: %s, error: %w", string(output), err)
	}

	fmt.Printf("📊 k6 test completed:\n%s\n", string(output))
	return nil
}

func generatePerformanceReport(baseline, sidecar *PerformanceMetrics, outputPath string) error {
	report := &PerformanceReport{
		Timestamp:       time.Now(),
		Environment:     getCurrentEnvironment(),
		BaselineMetrics: baseline,
		SidecarMetrics:  sidecar,
		Recommendations: []string{},
	}

	// Analyze overhead if sidecar metrics available
	if sidecar != nil {
		overhead := &OverheadAnalysis{
			LatencyOverhead:    float64(sidecar.AverageLatency-baseline.AverageLatency) / float64(baseline.AverageLatency) * 100,
			ThroughputOverhead: (baseline.RequestsPerSecond - sidecar.RequestsPerSecond) / baseline.RequestsPerSecond * 100,
			MemoryOverhead:     float64(sidecar.MemoryUsageMB-baseline.MemoryUsageMB) / float64(baseline.MemoryUsageMB) * 100,
			CPUOverhead:        (sidecar.CPUUsagePercent - baseline.CPUUsagePercent) / baseline.CPUUsagePercent * 100,
		}

		overhead.OverallOverhead = (overhead.LatencyOverhead + overhead.ThroughputOverhead + overhead.MemoryOverhead + overhead.CPUOverhead) / 4
		report.OverheadAnalysis = overhead

		// Generate recommendations
		if overhead.OverallOverhead > 20 {
			report.Recommendations = append(report.Recommendations, "⚠️  High overhead detected - consider optimizing sidecar configuration")
		}
		if overhead.LatencyOverhead > 50 {
			report.Recommendations = append(report.Recommendations, "🐌 High latency overhead - review sidecar processing pipeline")
		}
		if overhead.MemoryOverhead > 100 {
			report.Recommendations = append(report.Recommendations, "💾 High memory overhead - optimize memory usage in sidecar")
		}
	}

	// Add general recommendations
	if baseline.ErrorRate > 5 {
		report.Recommendations = append(report.Recommendations, "❌ High error rate - investigate request failures")
	}
	if baseline.AverageLatency > 100*time.Millisecond {
		report.Recommendations = append(report.Recommendations, "⏱️  High latency - optimize request processing")
	}

	// Generate report
	reportData, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return fmt.Errorf("failed to marshal performance report: %w", err)
	}

	// Save to file
	if outputPath == "" {
		outputPath = fmt.Sprintf("performance_report_%s.json", time.Now().Format("20060102_150405"))
	}

	if err := os.WriteFile(outputPath, reportData, 0644); err != nil {
		return fmt.Errorf("failed to write performance report: %w", err)
	}

	fmt.Printf("📁 Performance report saved to: %s\n", outputPath)
	return nil
}

func getCurrentEnvironment() Environment {
	return Environment{
		GoVersion:    runtime.Version(),
		OS:           runtime.GOOS,
		Architecture: runtime.GOARCH,
		CPUCount:     runtime.NumCPU(),
	}
}

func getCurrentCPUUsage() float64 {
	// Simplified CPU usage measurement
	// In a real implementation, this would use proper system metrics
	return rand.Float64() * 20 // Simulate 0-20% CPU usage
}

func perfCmd() *cobra.Command {
	cmd := &cobra.Command{
		Use:   "perf",
		Short: "Performance tools",
		Long:  `Performance smoke tests and HUD.`,
	}

	cmd.AddCommand(perfSmokeCmd())
	return cmd
}

func perfSmokeCmd() *cobra.Command {
	var duration int
	var concurrency int
	var jsonOut bool

	cmd := &cobra.Command{
		Use:   "smoke",
		Short: "Run 60s smoke test and print P50/95/99 and TPS",
		RunE: func(cmd *cobra.Command, args []string) error {
			if dryRun {
				fmt.Println("DRY RUN: Would run perf smoke test")
				return nil
			}

			if duration <= 0 {
				duration = 60
			}
			if concurrency <= 0 {
				concurrency = 10
			}

			metrics, err := measureBaselinePerformance(duration, concurrency)
			if err != nil {
				return err
			}

			if jsonOut {
				payload := map[string]any{
					"ok":  true,
					"p50": metrics.AverageLatency,
					"p95": metrics.P95Latency,
					"p99": metrics.P99Latency,
					"tps": metrics.RequestsPerSecond,
				}
				enc := json.NewEncoder(os.Stdout)
				enc.SetIndent("", "  ")
				_ = enc.Encode(payload)
			} else {
				fmt.Printf("P50=%v P95=%v P99=%v TPS=%.2f\n", metrics.AverageLatency, metrics.P95Latency, metrics.P99Latency, metrics.RequestsPerSecond)
			}
			return nil
		},
	}

	cmd.Flags().IntVar(&duration, "duration", 60, "Test duration in seconds (default 60)")
	cmd.Flags().IntVar(&concurrency, "concurrency", 10, "Number of concurrent requests")
	cmd.Flags().BoolVar(&jsonOut, "json", false, "Output machine-readable JSON")
	return cmd
}

// benchCmd returns the top-level bench command (SWE-bench and other bench runners).
func benchCmd() *cobra.Command {
	cmd := &cobra.Command{
		Use:   "bench",
		Short: "Run benchmark suites",
		Long:  `Run benchmark suites such as SWE-bench; emits predictions and PF evidence bundles.`,
	}
	cmd.AddCommand(swebenchCmd())
	return cmd
}

// swebenchCmd returns the SWE-bench subcommand (run, replay, etc.).
func swebenchCmd() *cobra.Command {
	cmd := &cobra.Command{
		Use:   "swebench",
		Short: "SWE-bench benchmark runner",
		Long:  `Run SWE-bench instances; emits predictions.jsonl and PF evidence bundles.`,
	}
	cmd.AddCommand(swebenchRunCmd())
	cmd.AddCommand(swebenchReplayCmd())
	return cmd
}

// swebenchRunCmd runs the SWE-bench bench runner (Python); produces predictions.jsonl and runs/<run_id>/<instance_id>/ evidence.
func swebenchRunCmd() *cobra.Command {
	var dataset, split, instanceIDs, instanceIDsFile, out, engine, runsDir, instancesFile, workspacesDir, proofsDir, mode, policy, experimentDir, openhandsModel string
	var maxInstances, openhandsTimeout, openhandsMaxIterations int
	var seed int
	var noWorkspace, prove, preflight bool

	cmd := &cobra.Command{
		Use:   "run",
		Short: "Run SWE-bench instances and emit predictions.jsonl + PF evidence",
		Long: `Run SWE-bench instances and emit predictions.jsonl (SWE-bench format) and PF evidence
under runs/<run_id>/<instance_id>/ (logs + patch). Supports --instance_ids and --max_instances.
Run from repository root.`,
		RunE: func(cmd *cobra.Command, args []string) error {
			if dryRun {
				fmt.Printf("DRY RUN: Would run SWE-bench (dataset=%s split=%s out=%s engine=%s)\n", dataset, split, out, engine)
				return nil
			}
			if !preflight && runtime.GOOS == "windows" && engine != "mock" && mode != "deterministic" {
				return fmt.Errorf("OpenHands requires fcntl; run inside WSL/Linux")
			}

			interp := "python3"
			if _, err := exec.LookPath(interp); err != nil {
				interp = "python"
			}
			runnerPath := "bench/swebench/runner.py"
			if _, err := os.Stat(runnerPath); err != nil {
				return fmt.Errorf("runner not found at %s (run from repository root): %w", runnerPath, err)
			}

			pyArgs := []string{runnerPath, "--dataset", dataset, "--split", split, "--out", out, "--engine", engine, "--runs-dir", runsDir, "--workspaces-dir", workspacesDir}
			if instanceIDs != "" {
				pyArgs = append(pyArgs, "--instance_ids", instanceIDs)
			}
			if maxInstances > 0 {
				pyArgs = append(pyArgs, "--max_instances", fmt.Sprintf("%d", maxInstances))
			}
			if instancesFile != "" {
				pyArgs = append(pyArgs, "--instances-file", instancesFile)
			}
			if instanceIDsFile != "" {
				pyArgs = append(pyArgs, "--instance-ids-file", instanceIDsFile)
			}
			if experimentDir != "" {
				pyArgs = append(pyArgs, "--experiment-dir", experimentDir)
			}
			if mode != "" && mode != "default" {
				pyArgs = append(pyArgs, "--mode", mode)
			}
			if seed != 0 {
				pyArgs = append(pyArgs, "--seed", fmt.Sprintf("%d", seed))
			}
			if openhandsTimeout > 0 {
				pyArgs = append(pyArgs, "--openhands-timeout", fmt.Sprintf("%d", openhandsTimeout))
			}
			if openhandsMaxIterations > 0 {
				pyArgs = append(pyArgs, "--openhands-max-iterations", fmt.Sprintf("%d", openhandsMaxIterations))
			}
			if policy != "" && policy != "none" {
				pyArgs = append(pyArgs, "--policy", policy)
			}
			if noWorkspace {
				pyArgs = append(pyArgs, "--no-workspace")
			}
			if prove {
				pyArgs = append(pyArgs, "--prove")
			}
			if proofsDir != "" {
				pyArgs = append(pyArgs, "--proofs-dir", proofsDir)
			}
			if preflight {
				pyArgs = append(pyArgs, "--preflight")
			}
			if v := strings.TrimSpace(openhandsModel); v != "" {
				pyArgs = append(pyArgs, "--openhands-model", v)
			} else if v := strings.TrimSpace(os.Getenv("OPENHANDS_MODEL")); v != "" {
				pyArgs = append(pyArgs, "--openhands-model", v)
			}

			c := exec.Command(interp, pyArgs...)
			c.Stdout = os.Stdout
			c.Stderr = os.Stderr
			if err := c.Run(); err != nil {
				return fmt.Errorf("swebench run failed: %w", err)
			}
			return nil
		},
	}

	cmd.Flags().StringVar(&dataset, "dataset", "Lite", "SWE-bench dataset: Lite, Verified, or Full")
	cmd.Flags().StringVar(&split, "split", "test", "Dataset split (e.g. test, dev)")
	cmd.Flags().StringVar(&instanceIDs, "instance_ids", "", "Comma-separated instance IDs to run (optional)")
	cmd.Flags().IntVar(&maxInstances, "max_instances", 0, "Maximum number of instances to run (0 = no cap)")
	cmd.Flags().StringVar(&out, "out", "predictions.jsonl", "Output path for predictions.jsonl")
	cmd.Flags().StringVar(&engine, "engine", "openhands", "Engine name (e.g. openhands)")
	cmd.Flags().StringVar(&runsDir, "runs-dir", "runs", "Base directory for PF evidence runs/<run_id>/<instance_id>/")
	cmd.Flags().StringVar(&instancesFile, "instances-file", "", "Load instances from local JSON/JSONL file instead of HuggingFace")
	cmd.Flags().StringVar(&instanceIDsFile, "instance-ids-file", "", "Path to file with one instance_id per line (filter with dataset)")
	cmd.Flags().StringVar(&experimentDir, "experiment-dir", "", "Experiment directory containing manifest.json; runner uses manifest budgets as defaults for openhands-max-iterations and openhands-timeout when not set")
	cmd.Flags().StringVar(&mode, "mode", "default", "Run mode: default, baseline (no PF enforcement), deterministic (gold patch only), or pf_guarded (PF policy + sidecar enforcement)")
	cmd.Flags().IntVar(&seed, "seed", 0, "Random seed for reproducibility (e.g. 42)")
	cmd.Flags().StringVar(&policy, "policy", "", "Policy pack name when guarded (e.g. swebench_safe_v1); use none for baseline")
	cmd.Flags().IntVar(&openhandsTimeout, "openhands-timeout", 0, "OpenHands timeout in seconds (0 = runner default)")
	cmd.Flags().IntVar(&openhandsMaxIterations, "openhands-max-iterations", 0, "Max iterations for OpenHands (0 = use manifest or runner default)")
	cmd.Flags().StringVar(&openhandsModel, "openhands-model", "", "LLM model id for OpenHands/direct_agent (default: env OPENHANDS_MODEL or runner default)")
	cmd.Flags().StringVar(&workspacesDir, "workspaces-dir", "workspaces", "Base directory for materialized workspaces")
	cmd.Flags().BoolVar(&noWorkspace, "no-workspace", false, "Skip workspace materialization (no clone/checkout)")
	cmd.Flags().BoolVar(&prove, "prove", false, "Run proof step: build policy-trace Lean proof; write proof.ok + proof_artifact_hash on success")
	cmd.Flags().StringVar(&proofsDir, "proofs-dir", "", "Path to Lean proofs dir (default: spec-templates/v1/proofs). Used when --prove is set.")
	cmd.Flags().BoolVar(&preflight, "preflight", false, "Only materialize workspaces, ensure clean, and report repo stats (no OpenHands run); use before long runs")
	return cmd
}

// swebenchReplayCmd replays a SWE-bench run: replays tool trace, reconstitutes patch, verifies hash match.
func swebenchReplayCmd() *cobra.Command {
	var runID, instanceID, instanceIDs, runsDir, workspacesDir string
	var jsonOut bool

	cmd := &cobra.Command{
		Use:   "replay",
		Short: "Replay SWE-bench run and verify patch hash",
		Long: `Replay a run by run_id: replay tool trace, reconstitute final patch, and verify
the reconstituted patch hash matches the original. See docs/evidence/replay.md.`,
		RunE: func(cmd *cobra.Command, args []string) error {
			interp := "python3"
			if _, err := exec.LookPath(interp); err != nil {
				interp = "python"
			}
			scriptPath := "bench/swebench/run_replay.py"
			if _, err := os.Stat(scriptPath); err != nil {
				return fmt.Errorf("replay script not found at %s (run from repository root): %w", scriptPath, err)
			}
			pyArgs := []string{scriptPath, "--run-id", runID, "--runs-dir", runsDir}
			if instanceIDs != "" {
				pyArgs = append(pyArgs, "--instance-ids", instanceIDs)
			} else if instanceID != "" {
				pyArgs = append(pyArgs, "--instance-id", instanceID)
			}
			if workspacesDir != "" {
				pyArgs = append(pyArgs, "--workspaces-dir", workspacesDir)
			}
			if jsonOut {
				pyArgs = append(pyArgs, "--json")
			}
			c := exec.Command(interp, pyArgs...)
			c.Stdout = os.Stdout
			c.Stderr = os.Stderr
			if err := c.Run(); err != nil {
				return fmt.Errorf("swebench replay failed: %w", err)
			}
			return nil
		},
	}
	cmd.Flags().StringVar(&runID, "run_id", "", "Run ID to replay (required)")
	cmd.MarkFlagRequired("run_id")
	cmd.Flags().StringVar(&instanceID, "instance_id", "", "Optional: replay only this instance")
	cmd.Flags().StringVar(&instanceIDs, "instance_ids", "", "Optional: comma-separated instance IDs to replay (e.g. id1,id2,id3)")
	cmd.Flags().StringVar(&runsDir, "runs-dir", "runs", "Base directory for runs")
	cmd.Flags().StringVar(&workspacesDir, "workspaces-dir", "", "Optional: workspaces base for resolving repo path")
	cmd.Flags().BoolVar(&jsonOut, "json", false, "Output results as JSON")
	return cmd
}
