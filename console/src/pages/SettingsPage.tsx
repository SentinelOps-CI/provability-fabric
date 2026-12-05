import React, { useState, useEffect } from 'react';
import { toast } from 'react-hot-toast';
import {
  Cog6ToothIcon,
  ShieldCheckIcon,
  GlobeAltIcon,
} from '@heroicons/react/24/outline';
import { getTelemetryOpt, setTelemetryOpt } from '../services/api';

interface PlatformSettings {
  mode: 'local_loopback' | 'end_to_end';
  egress_profile: 'default' | 'strict';
  attestation_flags: {
    require_witness_validation: boolean;
    require_label_derivation: boolean;
    require_epoch_validation: boolean;
    enable_morph_integration: boolean;
  };
  performance: {
    sidecar_decision_timeout_ms: number;
    egress_write_timeout_ms: number;
    proof_cache_ttl_hours: number;
  };
  security: {
    tls_everywhere: boolean;
    jwt_auth: boolean;
    rbac_enabled: boolean;
    rls_enforcement: boolean;
  };
}

export default function SettingsPage() {
  const [settings, setSettings] = useState<PlatformSettings>({
    mode: 'end_to_end',
    egress_profile: 'strict',
    attestation_flags: {
      require_witness_validation: true,
      require_label_derivation: true,
      require_epoch_validation: true,
      enable_morph_integration: false,
    },
    performance: {
      sidecar_decision_timeout_ms: 2000,
      egress_write_timeout_ms: 1000,
      proof_cache_ttl_hours: 24,
    },
    security: {
      tls_everywhere: true,
      jwt_auth: true,
      rbac_enabled: true,
      rls_enforcement: true,
    },
  });

  const [hasChanges, setHasChanges] = useState(false);
  const [telemetryEnabled, setTelemetryEnabled] = useState<boolean | null>(null);
  const [telemetryBusy, setTelemetryBusy] = useState(false);
  const [telemetryError, setTelemetryError] = useState(false);

  useEffect(() => {
    let active = true;
    getTelemetryOpt().then((d) => {
      if (typeof d?.enabled !== 'boolean') throw new Error('invalid telemetry state');
      if (active) setTelemetryEnabled(d.enabled);
    }).catch(() => { if (active) setTelemetryError(true); });
    return () => { active = false; };
  }, []);

  const handleSettingChange = (section: keyof PlatformSettings, key: string, value: any) => {
    setSettings(prev => ({
      ...prev,
      [section]: {
        ...(prev[section] as Record<string, any>),
        [key]: value,
      },
    }));
    setHasChanges(true);
  };

  const handleModeChange = (mode: 'local_loopback' | 'end_to_end') => {
    setSettings(prev => ({ ...prev, mode }));
    setHasChanges(true);
  };

  const handleProfileChange = (profile: 'default' | 'strict') => {
    setSettings(prev => ({ ...prev, egress_profile: profile }));
    setHasChanges(true);
  };

  const handleResetSettings = () => {
    // Reset to defaults
    setSettings({
      mode: 'end_to_end',
      egress_profile: 'strict',
      attestation_flags: {
        require_witness_validation: true,
        require_label_derivation: true,
        require_epoch_validation: true,
        enable_morph_integration: false,
      },
      performance: {
        sidecar_decision_timeout_ms: 2000,
        egress_write_timeout_ms: 1000,
        proof_cache_ttl_hours: 24,
      },
      security: {
        tls_everywhere: true,
        jwt_auth: true,
        rbac_enabled: true,
        rls_enforcement: true,
      },
    });
    setHasChanges(false);
    toast('Local preview reset; no platform configuration changed');
  };

  const refreshTelemetry = async () => {
    setTelemetryBusy(true);
    setTelemetryError(false);
    try {
      const observed = await getTelemetryOpt();
      if (typeof observed?.enabled !== 'boolean') throw new Error('invalid telemetry state');
      setTelemetryEnabled(observed.enabled);
    } catch {
      setTelemetryEnabled(null);
      setTelemetryError(true);
    } finally {
      setTelemetryBusy(false);
    }
  };

  const handleTelemetryToggle = async (enabled: boolean) => {
    if (telemetryBusy || telemetryEnabled === null) return;
    setTelemetryBusy(true);
    setTelemetryError(false);
    try {
      const resp = await setTelemetryOpt(enabled);
      if (resp?.ok !== true || resp.enabled !== enabled) throw new Error('unconfirmed update');
      const observed = await getTelemetryOpt();
      if (observed?.enabled !== enabled) throw new Error('readback mismatch');
      setTelemetryEnabled(observed.enabled);
      toast(enabled ? 'Telemetry API reports enabled' : 'Telemetry API reports disabled');
    } catch {
      setTelemetryEnabled(null);
      setTelemetryError(true);
      toast.error('Telemetry update unconfirmed; refresh to read current state');
    } finally {
      setTelemetryBusy(false);
    }
  };

  return (
    <div className="space-y-6">
      <div className="md:flex md:items-center md:justify-between">
        <div className="flex-1 min-w-0">
          <h2 className="text-2xl font-bold leading-7 text-gray-900 sm:text-3xl sm:truncate">
            Settings
          </h2>
          <p className="mt-1 text-sm text-gray-500">
            Preview platform behavior, security, and performance settings
          </p>
        </div>
        {hasChanges && (
          <div className="mt-4 flex space-x-2 md:mt-0 md:ml-4">
            <button
              onClick={handleResetSettings}
              className="inline-flex items-center px-4 py-2 border border-gray-300 rounded-md shadow-sm text-sm font-medium text-gray-700 bg-white hover:bg-gray-50 focus:outline-none focus:ring-2 focus:ring-offset-2 focus:ring-blue-500"
            >
              Reset preview
            </button>
          </div>
        )}
      </div>

      <div role="status" data-testid="local-preview-notice" className="rounded-md border border-amber-300 bg-amber-50 p-4 text-sm text-gray-900">
        Local preview only. Platform settings below are illustrative defaults, not observed runtime configuration.
        Changes are not saved, deployed, or enforced and are lost on reload. Telemetry has a separate API.
      </div>

      {/* Telemetry */}
      <div className="bg-white shadow rounded-lg">
        <div className="px-4 py-5 sm:p-6">
          <h3 className="text-lg font-medium text-gray-900 mb-4">Telemetry</h3>
          <div className="flex items-center justify-between">
            <div>
              <div className="text-sm text-gray-900">Anonymous usage telemetry</div>
              <div className="text-xs text-gray-500">API-reported telemetry preference; not proof of runtime enforcement.</div>
            </div>
            <label className="inline-flex items-center cursor-pointer">
              <input
                type="checkbox"
                aria-label="Telemetry preference"
                data-testid="telemetry-preference"
                checked={telemetryEnabled === true}
                disabled={telemetryEnabled === null || telemetryBusy}
                onChange={(e) => handleTelemetryToggle(e.target.checked)}
                className="sr-only peer"
              />
              <div className="w-11 h-6 bg-gray-200 peer-focus:outline-none rounded-full peer peer-checked:bg-blue-600 relative">
                <div className={`absolute top-0.5 left-0.5 w-5 h-5 bg-white rounded-full transition ${telemetryEnabled ? 'translate-x-5' : ''}`} />
              </div>
            </label>
          </div>
          <p data-testid="telemetry-status" role="status" className="mt-2 text-sm">
            {telemetryBusy ? 'Checking telemetry preference' : telemetryEnabled === null ?
              (telemetryError ? 'Telemetry state unconfirmed' : 'Loading telemetry preference') :
              (telemetryEnabled ? 'API reports telemetry enabled' : 'API reports telemetry disabled')}
          </p>
          {telemetryEnabled === null && telemetryError && (
            <button type="button" onClick={refreshTelemetry} disabled={telemetryBusy} className="mt-2 text-blue-700">
              Refresh telemetry preference
            </button>
          )}
        </div>
      </div>

      {/* Mode Configuration */}
      <div className="bg-white shadow rounded-lg">
        <div className="px-4 py-5 sm:p-6">
          <h3 className="text-lg font-medium text-gray-900 mb-4 flex items-center">
            <Cog6ToothIcon className="h-5 w-5 mr-2" />
            Platform Mode
          </h3>
          <div className="space-y-4">
            <div className="flex items-center space-x-4">
              <label className="flex items-center">
                <input
                  type="radio"
                  checked={settings.mode === 'local_loopback'}
                  onChange={() => handleModeChange('local_loopback')}
                  className="h-4 w-4 text-blue-600 focus:ring-blue-500 border-gray-300"
                />
                <span className="ml-2 text-sm text-gray-700">Local Loopback</span>
              </label>
              <label className="flex items-center">
                <input
                  type="radio"
                  checked={settings.mode === 'end_to_end'}
                  onChange={() => handleModeChange('end_to_end')}
                  className="h-4 w-4 text-blue-600 focus:ring-blue-500 border-gray-300"
                />
                <span className="ml-2 text-sm text-gray-700">End-to-End</span>
              </label>
            </div>
            <p className="text-xs text-gray-500">
              Local Loopback: P95 &lt; 1ms target | End-to-End: P95 &lt; 2ms target
            </p>
          </div>
        </div>
      </div>

      {/* Egress Profile */}
      <div className="bg-white shadow rounded-lg">
        <div className="px-4 py-5 sm:p-6">
          <h3 className="text-lg font-medium text-gray-900 mb-4 flex items-center">
            <GlobeAltIcon className="h-5 w-5 mr-2" />
            Egress Profile
          </h3>
          <div className="space-y-4">
            <div className="flex items-center space-x-4">
              <label className="flex items-center">
                <input
                  type="radio"
                  checked={settings.egress_profile === 'default'}
                  onChange={() => handleProfileChange('default')}
                  className="h-4 w-4 text-blue-600 focus:ring-blue-500 border-gray-300"
                />
                <span className="ml-2 text-sm text-gray-700">Default</span>
              </label>
              <label className="flex items-center">
                <input
                  type="radio"
                  checked={settings.egress_profile === 'strict'}
                  onChange={() => handleProfileChange('strict')}
                  className="h-4 w-4 text-blue-600 focus:ring-blue-500 border-gray-300"
                />
                <span className="ml-2 text-sm text-gray-700">Strict (EGRESS-DET-P1)</span>
              </label>
            </div>
            <p className="text-xs text-gray-500">
              Strict mode is intended to use deterministic egress with fixed chunk sizes and flush cadence; this preview does not establish enforcement.
            </p>
          </div>
        </div>
      </div>

      {/* Attestation Flags */}
      <div className="bg-white shadow rounded-lg">
        <div className="px-4 py-5 sm:p-6">
          <h3 className="text-lg font-medium text-gray-900 mb-4 flex items-center">
            <ShieldCheckIcon className="h-5 w-5 mr-2" />
            Attestation Flags
          </h3>
          <div className="space-y-4">
            {Object.entries(settings.attestation_flags).map(([key, value]) => (
              <label key={key} className="flex items-center">
                <input
                  type="checkbox"
                  checked={value}
                  onChange={(e) => handleSettingChange('attestation_flags', key, e.target.checked)}
                  className="h-4 w-4 text-blue-600 focus:ring-blue-500 border-gray-300 rounded"
                />
                <span className="ml-2 text-sm text-gray-700">
                  {key.replace(/_/g, ' ').replace(/\b\w/g, l => l.toUpperCase())}
                </span>
              </label>
            ))}
          </div>
        </div>
      </div>

      {/* Performance Settings */}
      <div className="bg-white shadow rounded-lg">
        <div className="px-4 py-5 sm:p-6">
          <h3 className="text-lg font-medium text-gray-900 mb-4">Performance Settings</h3>
          <div className="grid grid-cols-1 md:grid-cols-3 gap-4">
            <div>
              <label className="block text-sm font-medium text-gray-700 mb-1">
                Sidecar Decision Timeout (ms)
              </label>
              <input
                type="number"
                value={settings.performance.sidecar_decision_timeout_ms}
                onChange={(e) => handleSettingChange('performance', 'sidecar_decision_timeout_ms', parseInt(e.target.value))}
                className="block w-full border-gray-300 rounded-md shadow-sm focus:ring-blue-500 focus:border-blue-500"
              />
            </div>
            <div>
              <label className="block text-sm font-medium text-gray-700 mb-1">
                Egress Write Timeout (ms)
              </label>
              <input
                type="number"
                value={settings.performance.egress_write_timeout_ms}
                onChange={(e) => handleSettingChange('performance', 'egress_write_timeout_ms', parseInt(e.target.value))}
                className="block w-full border-gray-300 rounded-md shadow-sm focus:ring-blue-500 focus:border-blue-500"
              />
            </div>
            <div>
              <label className="block text-sm font-medium text-gray-700 mb-1">
                Proof Cache TTL (hours)
              </label>
              <input
                type="number"
                value={settings.performance.proof_cache_ttl_hours}
                onChange={(e) => handleSettingChange('performance', 'proof_cache_ttl_hours', parseInt(e.target.value))}
                className="block w-full border-gray-300 rounded-md shadow-sm focus:ring-blue-500 focus:border-blue-500"
              />
            </div>
          </div>
        </div>
      </div>

      {/* Security Settings */}
      <div className="bg-white shadow rounded-lg">
        <div className="px-4 py-5 sm:p-6">
          <h3 className="text-lg font-medium text-gray-900 mb-4">Security Settings</h3>
          <div className="space-y-4">
            {Object.entries(settings.security).map(([key, value]) => (
              <label key={key} className="flex items-center justify-between">
                <span className="text-sm text-gray-700">
                  {key.replace(/_/g, ' ').replace(/\b\w/g, l => l.toUpperCase())}
                </span>
                <input
                  type="checkbox"
                  checked={value}
                  onChange={(e) => handleSettingChange('security', key, e.target.checked)}
                  className="h-4 w-4 text-blue-600 focus:ring-blue-500 border-gray-300 rounded"
                />
              </label>
            ))}
          </div>
        </div>
      </div>
    </div>
  );
}