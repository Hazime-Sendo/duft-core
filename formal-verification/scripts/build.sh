#!/usr/bin/env bash
set -e
cd "$(dirname "$0")/.."
lake exe cache get || true
lake build
