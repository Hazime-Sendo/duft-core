#!/usr/bin/env bash
cd "$(dirname "$0")/.."
sha256sum -c SHA256SUMS
