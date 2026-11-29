# Prospective ledger resolution

The native audit at run 46233507069 reported five high production affected
package entries in each lockfile, including the Apollo/GraphQL Tools chain
and jws. It also reported three moderate entries. The resolver experiment
migrates the three existing Express middleware imports to Apollo's separate
Express 4 integration and uses npm to resolve Apollo >=5.5.0 within major
5, GraphQL >=16.11.0 within major 16, and Morgan >=1.12.1 within major 1.
No lockfile is hand edited. npm audit fix runs without force; unresolved
advisories are retained and fail the high/critical production gate.

The generated manifest, both lockfiles, diff and advisory reports are
prospective artifacts. Review every changed package and graph before import.
A native passing candidate still needs RBAC and central CI on the imported
tree. The experiment does not modify the currently committed dependencies.
