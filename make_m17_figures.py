import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 10.5,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.linewidth": 0.9,
    "figure.dpi": 300,
})

# ==============================================================================
# FIGURE 1: Fejer-Euler C_cb(3, n) <= min(G_n, 3) & Sharpness M(Delta_{d-1}^{(n)}) -> d
# ==============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.4))

# Panel A: Landau G_n vs Fejer-Euler 3 vs Hartz 49*sqrt(6)
n_max = 1000
ns = np.arange(1, n_max + 1)
G = np.zeros(n_max + 1)
c = 1.0
acc = 0.0
for k in range(n_max + 1):
    acc += c * c
    G[k] = acc
    c *= (2 * k + 1) / (2 * k + 2)
Gn = G[1:]
env = np.minimum(Gn, 3.0)
n_cross = int(np.where(Gn <= 3.0)[0][-1]) + 1  # exact n where G_n <= 3 < G_{n+1}
print(f"Plot check: exact crossover n* = {n_cross}, G[n*] = {G[n_cross]:.6f}, G[n*+1] = {G[n_cross+1]:.6f}")

hartz = 49.0 * math.sqrt(6.0)
ax1.axhline(hartz, color="#8B0000", ls="--", lw=1.6, label=rf"Hartz (2025): $49\sqrt{{6}} \approx {hartz:.1f}$")
ax1.semilogx(ns, Gn, color="#2B5B84", ls="-.", lw=1.5, label=r"Landau bound $G_n$")
ax1.axhline(3.0, color="#D95F02", ls=":", lw=1.5, label=r"Fejér–Euler bound $3$")
ax1.semilogx(ns, env, color="#111111", lw=2.3, label=r"Theorem 1: $\min(G_n, 3)$")
ax1.scatter([n_cross], [G[n_cross]], color="#D95F02", edgecolor="black", s=48, zorder=5)
ax1.annotate(
    rf"Crossover $n^*={n_cross}$",
    xy=(n_cross, 3.0), xytext=(55, 8.5),
    arrowprops=dict(arrowstyle="->", lw=0.9, color="#333333"),
    fontsize=9.2,
)
ax1.scatter([2], [89.0 / 64.0], color="#1B9E77", edgecolor="black", s=46, zorder=5)
ax1.annotate(
    r"$G_2 = \frac{89}{64} \approx 1.391$",
    xy=(2, 89.0 / 64.0), xytext=(2.8, 4.8),
    arrowprops=dict(arrowstyle="->", lw=0.9, color="#1B9E77"),
    fontsize=9.2, color="#1B9E77",
)
ax1.axhline(1.231288, color="#7570B3", ls="--", lw=1.2, label=r"Deformed KV ($n=2$): $1.2313$")
ax1.set_yscale("log")
ax1.set_xlim(1, n_max)
ax1.set_ylim(0.95, 210)
ax1.set_xlabel(r"Homogeneous degree $n$")
ax1.set_ylabel(r"Upper / lower bound on $C_{\mathrm{cb}}(3, n)$")
ax1.set_title(r"(a) Tridisk Homogeneous Constant $C_{\mathrm{cb}}(3, n)$")
ax1.grid(True, which="both", alpha=0.25, lw=0.5)
ax1.legend(loc="upper left", bbox_to_anchor=(0.01, 0.84), frameon=True, framealpha=0.94)

# Panel B: Sharpness of L^1(T^d)-analytic partition limit M(Delta_{d-1}^{(n)}) -> d
log10_n = np.linspace(1.0, 14.0, 300)
n_vals = 10.0 ** log10_n
gamma_em = 0.5772156649015329
colors = {3: "#1B9E77", 4: "#D95F02", 5: "#7570B3"}
for d in [3, 4, 5]:
    M_val = np.floor(n_vals / (d - 1)) + 1.0
    H_val = np.log(M_val) + gamma_em + 0.5 / M_val
    lb = d / (1.0 + (d - 1) * math.pi / H_val)
    ax2.plot(log10_n, lb, color=colors[d], lw=2.0, label=rf"$d={d}$ Hardy lower bound")
    ax2.axhline(d, color=colors[d], ls="--", lw=1.1, alpha=0.75, label=rf"$d={d}$ Fejér–Euler limit")

ax2.set_xlim(1.0, 14.0)
ax2.set_ylim(0.5, 5.45)
ax2.set_xlabel(r"$\log_{10} n$")
ax2.set_ylabel(r"$M(\Delta_{d-1}^{(n)})$ bounds")
ax2.set_title(r"(b) Exact Sharpness $\lim_{n\to\infty} M(\Delta_{d-1}^{(n)}) = d$")
ax2.grid(True, alpha=0.25, lw=0.5)
ax2.legend(loc="lower right", ncol=1, frameon=True, framealpha=0.92, fontsize=8.3)

fig.tight_layout()
fig.savefig("fig1_fejer_euler_sharpness.png", dpi=300, bbox_inches="tight")
plt.close(fig)

# ==============================================================================
# FIGURE 2: Polydisk Bohr-Agler Radius Asymptotics & Exact Weingarten Kurtosis
# ==============================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.4))

# Panel A: K(A_d) / sqrt(log d / d) vs log10(d)
log10_ds = np.linspace(2.0, 14.0, 120)
knese_ratios = []
our_ratios = []
for l10d in log10_ds:
    d = 10.0 ** l10d
    logd = math.log(d)
    asymp = math.sqrt(logd / d)
    # Knese: min_{m >= 1} q^{1/(2m) - 1/2} with q = floor(d / m)
    kb = 1e9
    for m in range(1, min(int(d), 120) + 1):
        q = int(d // m)
        if q >= 2:
            val = math.exp((0.5 / m - 0.5) * math.log(q))
            if val < kb:
                kb = val
    knese_ratios.append(kb / asymp)

    # Our Theorem 4 bound: exact stable log(C(d, m)) = sum_{j=0}^{m-1} log(d - j) - lgamma(m + 1)
    ob = 1e9
    for m in range(1, min(int(d), 120) + 1):
        log_C = sum(math.log(d - j) for j in range(m)) - math.lgamma(m + 1.0)
        log_num = 0.5 * math.log(2.0) + 1.0 + 0.5 * (m - 1) * math.log(d / (d - 1.0)) + 0.5 * (m + 1) * logd
        log_den = log_C + 0.5 * math.lgamma(m + 1.0)
        val = math.exp((log_num - log_den) / m)
        if val < ob:
            ob = val
    our_ratios.append(ob / asymp)

ax1.plot(log10_ds, knese_ratios, color="#8B0000", ls="--", lw=2.0, label=r"Knese (Oct 2025): $q^{1/(2m)-1/2}$")
ax1.axhline(math.e ** 0.5, color="#8B0000", ls=":", lw=1.1, alpha=0.75, label=r"Knese limit $e^{1/2} \approx 1.6487$")
ax1.plot(log10_ds, our_ratios, color="#1F78B4", lw=2.3, label=r"Theorem 4 (Haar-unitary realization)")
ax1.axhline(1.0, color="#1B9E77", ls="-.", lw=1.4, label=r"Exact limit $1$ (lower bound: $K_d$)")
ax1.fill_between(log10_ds, 1.0, np.minimum(knese_ratios, our_ratios), color="#1F78B4", alpha=0.08)
ax1.set_xlim(2.0, 14.0)
ax1.set_ylim(0.92, 2.35)
ax1.set_xlabel(r"$\log_{10} d$")
ax1.set_ylabel(r"Normalized ratio $K(\mathcal{A}_d) / \sqrt{(\ln d)/d}$")
ax1.set_title(r"(a) Resolution of Knese's Bohr–Agler Constant Gap")
ax1.grid(True, alpha=0.25, lw=0.5)
ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

# Panel B: Exact Weingarten 4th-moment kurtosis vs d for m=2,3,4,5 and universal bound 2*e^2*(d/(d-1))^{m-1}
from fractions import Fraction
from itertools import permutations

def wg4_f(a1, b1, a2, b2, c1, d1, c2, d2, d):
    if sorted((a1, a2)) != sorted((c1, c2)) or sorted((b1, b2)) != sorted((d1, d2)):
        return 0.0
    if a1 == a2 and b1 == b2:
        return 2.0 / (d * (d + 1))
    if a1 == a2 or b1 == b2:
        return 1.0 / (d * (d + 1))
    if ((c1 == a1 and d1 == b1 and c2 == a2 and d2 == b2) or
            (c1 == a2 and d1 == b2 and c2 == a1 and d2 == b1)):
        return 1.0 / (d * d - 1)
    return -1.0 / (d * (d * d - 1))

def exact_kurt_float(m, d):
    perms = list(permutations(range(m)))
    pi1 = tuple(range(m))
    total = 0.0
    for pi2 in perms:
        visited = [False] * m
        nontriv = []
        for i in range(m):
            if not visited[i]:
                cyc = []
                cur = i
                while not visited[cur]:
                    visited[cur] = True
                    cyc.append(cur)
                    cur = pi2[cur]
                if len(cyc) >= 2:
                    nontriv.append(cyc)
        k = len(nontriv)
        for mask in range(1 << k):
            sig1 = list(pi1)
            sig2 = list(pi2)
            for bit, cyc in enumerate(nontriv):
                if (mask >> bit) & 1:
                    for idx in cyc:
                        sig1[idx], sig2[idx] = sig2[idx], sig1[idx]
            prod = 1.0
            for r in range(m - 1):
                prod *= wg4_f(pi1[r], pi1[r + 1], pi2[r], pi2[r + 1],
                              sig1[r], sig1[r + 1], sig2[r], sig2[r + 1], d)
                if prod == 0.0:
                    break
            total += prod
    mfact = math.factorial(m)
    m4 = total * mfact / (d ** 4)
    m2 = mfact / (d ** (m + 1))
    return m4 / (m2 * m2)

ds_k = [6, 8, 10, 14, 20, 30, 50, 100]
cols_m = {2: "#1B9E77", 3: "#1F78B4", 4: "#D95F02", 5: "#7570B3"}
for m in [2, 3, 4, 5]:
    ks = [exact_kurt_float(m, d) for d in ds_k]
    ax2.plot(ds_k, ks, marker="o", ms=4.5, lw=1.7, color=cols_m[m], label=rf"Exact kurtosis ($m={m}$)")

d_smooth = np.linspace(6, 100, 200)
ub_m5 = 2.0 * (math.e ** 2) * ((d_smooth / (d_smooth - 1.0)) ** 4)
ax2.plot(d_smooth, ub_m5, color="#111111", ls="--", lw=1.8, label=r"Theorem 4 bound $2e^2 (d/(d-1))^{m-1}$ ($m=5$)")
ax2.axhline(2.0 * (math.e ** 2), color="#555555", ls=":", lw=1.1, label=r"Asymptotic bound $2e^2 \approx 14.78$")
ax2.set_xscale("log")
ax2.set_yscale("log")
ax2.set_xlim(5.5, 110)
ax2.set_ylim(1.6, 38.0)
ax2.set_xlabel(r"Dimension $d$ (log scale)")
ax2.set_ylabel(r"Kurtosis $\mathbb{E}[|c_S|^4] / (\mathbb{E}[|c_S|^2])^2$ (log scale)")
ax2.set_title(r"(b) Exact Haar-Unitary 4th-Moment Kurtosis vs. Bound")
ax2.grid(True, which="both", alpha=0.25, lw=0.5)
ax2.legend(loc="center right", frameon=True, framealpha=0.94, fontsize=8.1)

fig.tight_layout()
fig.savefig("fig2_bohr_agler_weingarten.png", dpi=300, bbox_inches="tight")
plt.close(fig)
print("FIGURES GENERATED OK")
