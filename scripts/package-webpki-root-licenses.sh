#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# Run after the locked Cargo build. Copy the licenses from the same registry
# packages that supplied the certificate data. A version change needs review.
set -eu

if [ "$#" -ne 2 ]; then
    echo "Usage: $0 retrieval-gateway|egress-firewall output-directory" >&2
    exit 2
fi
destination=$2
case "$1" in
    retrieval-gateway) versions="0.26.11 1.0.12" ;;
    egress-firewall) versions="1.0.12" ;;
    *) echo "Unsupported image: $1" >&2; exit 2 ;;
esac
registry=${CARGO_HOME:-"$HOME/.cargo"}/registry/src
digest=e271993808fec50ab29350b39539cdec611a9103f827e0aa26d61da70e2d33f8
mkdir -p "$destination"
for version in $versions; do
    set -- "$registry"/*/webpki-roots-"$version"/LICENSE
    if [ "$#" -ne 1 ] || [ ! -s "$1" ]; then
        echo "Expected exactly one license file for webpki-roots $version" >&2
        exit 1
    fi
    printf '%s  %s\n' "$digest" "$1" | sha256sum -c -
    cp "$1" "$destination/webpki-roots-$version.LICENSE"
done
