# Fejér–Euler Homogeneous von Neumann Inequality & Exact Polydisk Bohr–Agler Asymptotics

Dual-layer machine-checked verification suite accompanying:

> **The Fejér–Euler Homogeneous von Neumann Inequality ($C_{\mathrm{cb}}(3,n) \le 3$), Exact Sharpness of $L^1(\mathbb{T}^d)$-Analytic Partitions, Explicit Tridisk Besov Constants, and Exact Asymptotics of the Polydisk Bohr–Agler Radius**  
> Lluís Eriksson (2026)

## Main Results Verified

1. **Theorem 1 (Fejér–Euler Completely Bounded Homogeneous von Neumann Inequality):**
   $C_{\mathrm{cb}}(3,n) \le \min(G_n, 3) \le 3$ and $C_{\mathrm{cb}}(d,n) \le \min(G_n^{d-2}, d\,G_n^{d-3})$ for all $d \ge 3$, $n \ge 1$ ($>40\times$ improvement over Hartz 2025's $49\sqrt{6} \approx 120.025$), with $C_{\mathrm{cb}}(3,2) \le G_2 = \frac{89}{64} = 1.390625$ and exact Landau crossover $n^* = 434$ ($G_{434} < 3 < G_{435}$).
2. **Theorem 2 (Exact Sharpness of $L^1(\mathbb{T}^d)$-Analytic Measure Partitions):**
   $\frac{d}{1 + (d-1)\pi / H_{\lfloor n/(d-1)\rfloor + 1}} \le M(\Delta_{d-1}^{(n)}) \le d$, proving $\lim_{n\to\infty} M(\Delta_{d-1}^{(n)}) = d$.
3. **Theorem 3 (Explicit Tridisk Band-Limited & Besov Constants):**
   Explicit $(m,n)$-band-limited bound $3\min(n/m, \sum_{k=0}^{n-1}\frac{2}{2k+m+1})$ and explicit tridisk Besov constant $\|F\|_{\mathrm{SA},\mathrm{cb}} \le \|F(0)\| + 16.5 \int_0^1 \|(RF)_s\|_{\mathbb{D}^3}\,ds$.
4. **Theorem 4 (Exact Polydisk Bohr–Agler Radius Asymptotics):**
   $\lim_{d\to\infty} K(\mathcal{A}_d)/\sqrt{(\ln d)/d} = \lim_{d\to\infty} K(\mathcal{A}_d^{\mathrm{nc}})/\sqrt{(\ln d)/d} = 1$, closing Knese's October 2025 $[1, e^{1/2}]$ gap via random Haar-unitary matrix-product realizations and a universal fixed-point block-counting 4th-moment bound $\mathbb{E}[|c_S|^4]/(\mathbb{E}[|c_S|^2])^2 \le 2e^2 (d/(d-1))^{m-1}$.

## Reproducibility

### Layer 1: Standalone Pure-`Init` Lean 4.36.0
```bash
lean -o FejerEulerBohrAgler.olean FejerEulerBohrAgler.lean
LEAN_PATH=. lean AuditAxioms.lean
```
Verifies 24 audited theorems with pure `Init` (zero Mathlib, `0 sorryAx`, `0 ofReduceBool`, `0 trustCompiler`).

### Layer 2: AST-Audited Zero-Float Exact-$\mathbb{Q}$ Python Suite
```bash
python verify_m17_zero_float.py
pytest -q test_m17_cert.py
```
Verifies `AST_AUDIT = (0, 0, [])` (zero floating-point literals, casts, or numeric libraries) and 5/5 exact rational tests.
