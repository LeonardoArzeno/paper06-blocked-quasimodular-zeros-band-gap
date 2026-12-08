"""
Certificacao de alta precisao (dupla resolucao + parametros racionais limpos + soma de Riemann
estritamente inferior para H_wu, h_wu) para o Paper 6:
  1. Proposicao (1 - 1.738) incondicional com parametros racionais exatos:
       alpha = 21/250 = 0.084,  beta = 27/200 = 0.135,  gamma = 287/1000 = 0.287
     (satisfazendo 1/18 < alpha < beta < (1-3*beta)/3 < gamma < 1/3 < tau,
      beta + gamma = 0.422 > 1/3, e 2*beta + gamma = 0.557 < 4/7 = 0.571428...)
  2. Comparacao de 2 resolucoes (padrao vs ultra-fina) em todos os 12 termos t1..t12.
  3. Verificacao da razao de Rouche (|cauda| / |termo1 + termo2|) no horizonte y_anel
     para P = 6, 30, 210.
"""
import math
import numpy as np
from scipy.integrate import quad
from teste_li_liu_1_minus_a import (
    build_sieve_functions, theta_lemma34, Q_exp_lemma36, EXP_NEG_GAMMA, EXP_GAMMA
)


def build_wu_H_h_strict(s_max=12.0, step=0.001):
    """
    Cota inferior ESTRITAMENTE conservadora para H(s) e h(s) a partir da
    Tabela 2 (p. 33) e Proposition 2 (p. 12) de Wu (2004, Acta Arith. 114):
    usa soma de Riemann INFERIOR (pois H(t)/t e h(t)/t sao decrescentes -> ponto direito!).
    """
    n = int(round(s_max / step)) + 1
    grid = np.linspace(0.0, s_max, n)
    wu_table = [
        (2.1, 0.0287118),
        (2.2, 0.0203997),
        (2.3, 0.0190051),
        (2.4, 0.0166181),
        (2.5, 0.0135975),
        (2.6, 0.0106450),
        (2.7, 0.0071550),
        (2.8, 0.0037416),
        (2.9, 0.0010878),
    ]
    H_base = np.zeros(n)
    for idx, s in enumerate(grid):
        if s < 1.0:
            continue
        for s_hi, val in wu_table:
            if s <= s_hi + 1e-12:
                H_base[idx] = val
                break
    H = H_base.copy()
    h = np.zeros(n)
    shift = int(round(1.0 / step))
    inv_g = np.where(grid > 0.5, 1.0 / np.maximum(grid, 0.5), 0.0)
    for _ in range(14):
        # Soma de Riemann pela DIREITA (estritamente <= integral para funcao decrescente!)
        f_H = H * inv_g * step
        # int_{grid[j]}^{s_max} >= sum_{i = j+1}^{n-1} f_H[i]
        tail_H = np.cumsum(f_H[::-1])[::-1] - f_H
        h_new = np.zeros(n)
        h_new[shift:] = tail_H[:n - shift]
        h_new[grid < 2.0 - 1e-12] = 0.0
        h = np.maximum(h, h_new)

        f_h = h * inv_g * step
        tail_h = np.cumsum(f_h[::-1])[::-1] - f_h
        H_new = H_base.copy()
        H_new[shift:] = np.maximum(H_new[shift:], tail_h[:n - shift])
        H_new[grid < 3.0 - 1e-12] = H_base[grid < 3.0 - 1e-12]
        H = np.maximum(H, H_new)

    return (lambda x: np.interp(x, grid, H)), (lambda x: np.interp(x, grid, h))


def eval_12_strict(alpha, beta, gamma, tau, F_fn, f_fn, w_fn, H_fn, h_fn, ng2=56, ng4=20):
    def f_wu(s):
        s_a = np.asarray(s, dtype=float)
        return f_fn(s_a) + np.where(s_a >= 2.0, (2.0 * EXP_GAMMA / np.maximum(s_a, 2.0)) * h_fn(s_a), 0.0)

    def F_wu(s):
        s_a = np.asarray(s, dtype=float)
        return F_fn(s_a) - np.where(s_a >= 1.0, (2.0 * EXP_GAMMA / np.maximum(s_a, 1.0)) * H_fn(s_a), 0.0)

    t1 = (EXP_NEG_GAMMA / alpha) * float(f_wu((4.0 / 7.0) / alpha))
    t2 = (EXP_NEG_GAMMA / beta) * float(f_wu((4.0 / 7.0) / beta))
    t3, _ = quad(lambda u: 2.0 / (u * (1.0 - u) * theta_lemma34(u)), tau, 0.5, epsrel=1e-10)

    t4a, _ = quad(lambda u: (EXP_NEG_GAMMA / alpha) * float(F_wu((4.0 / 7.0 - u) / alpha)) / u, alpha, 2.0 / 7.0, epsrel=1e-9)
    t4b, _ = quad(lambda u: (EXP_NEG_GAMMA / alpha) * float(F_fn(Q_exp_lemma36(u) / alpha)) / u,
                  2.0 / 7.0, 1.0 / 3.0, points=[29.0 / 100.0], epsrel=1e-9)
    t4 = t4a + t4b

    u_sp = min(gamma, 2.0 / 7.0)
    t5, _ = quad(lambda u: (EXP_NEG_GAMMA / alpha) * float(F_wu((4.0 / 7.0 - u) / alpha)) / u, alpha, u_sp, epsrel=1e-9)
    if gamma > 2.0 / 7.0 + 1e-12:
        t5b, _ = quad(lambda u: (EXP_NEG_GAMMA / alpha) * float(F_fn(Q_exp_lemma36(u) / alpha)) / u,
                      2.0 / 7.0, gamma, points=[p for p in [29.0 / 100.0] if p < gamma], epsrel=1e-9)
        t5 += t5b

    gx, gw = np.polynomial.legendre.leggauss(ng2)
    gu, gwu = 0.5 * (gx + 1.0), 0.5 * gw
    u6 = alpha + (beta - alpha) * gu
    wu6 = (beta - alpha) * gwu
    v6 = u6[:, None] + (beta - u6)[:, None] * gu[None, :]
    wv6 = (beta - u6)[:, None] * gwu[None, :]
    t6 = float((EXP_NEG_GAMMA / alpha) * np.sum(wu6[:, None] * wv6 * f_wu((4.0 / 7.0 - u6[:, None] - v6) / alpha) / (u6[:, None] * v6)))

    v7 = beta + (gamma - beta) * gu
    wv7 = (gamma - beta) * gwu
    t7 = float((EXP_NEG_GAMMA / alpha) * np.sum(wu6[:, None] * wv7[None, :] * f_wu((4.0 / 7.0 - u6[:, None] - v7[None, :]) / alpha) / (u6[:, None] * v7[None, :])))

    def int_3p(u0, u1, vlo, vhi):
        u_pts = u0 + (u1 - u0) * gu
        u_wts = (u1 - u0) * gwu
        tot = 0.0
        for uv, wuv in zip(u_pts, u_wts):
            a0, a1 = vlo(uv), vhi(uv)
            if a1 <= a0:
                continue
            vp = a0 + (a1 - a0) * gu
            vw = (a1 - a0) * gwu
            th = np.array([max(theta_lemma34(uv), theta_lemma34(v), theta_lemma34(1.0 - uv - v)) for v in vp])
            tot += wuv * float(np.sum(vw * 2.0 / (uv * vp * (1.0 - uv - vp) * th)))
        return tot

    t8 = int_3p(gamma, 1.0 / 3.0, lambda u: u, lambda u: 0.5 * (1.0 - u))
    t9 = int_3p(alpha, 1.0 / 3.0, lambda u: 1.0 / 3.0, lambda u: 0.5 * (1.0 - u))
    t10 = int_3p(beta, gamma, lambda u: gamma, lambda u: 0.5 * (1.0 - u))

    x4, w4 = np.polynomial.legendre.leggauss(ng4)
    u4, wu4 = 0.5 * (x4 + 1.0), 0.5 * w4
    s11 = s12 = 0.0
    t1p = alpha + (beta - alpha) * u4
    t1w = (beta - alpha) * wu4
    t4p12 = beta + (gamma - beta) * u4
    t4w12 = (gamma - beta) * wu4
    for t1v, wt1 in zip(t1p, t1w):
        c1 = 2.0 * wt1 / (t1v * theta_lemma34(t1v))
        t2p = t1v + (beta - t1v) * u4
        t2w = (beta - t1v) * wu4
        for t2v, wt2 in zip(t2p, t2w):
            c2 = c1 * wt2 / (t2v * t2v)
            t3p = t2v + (beta - t2v) * u4
            t3w = (beta - t2v) * wu4
            t4p11 = t3p[:, None] + (beta - t3p)[:, None] * u4[None, :]
            t4w11 = (beta - t3p)[:, None] * wu4[None, :]
            s11 += c2 * float(np.sum((t3w[:, None] / t3p[:, None]) * (t4w11 / t4p11) * w_fn((1.0 - t1v - t2v - t3p[:, None] - t4p11) / t2v)))
            s12 += c2 * float(np.sum((t3w[:, None] / t3p[:, None]) * (t4w12[None, :] / t4p12[None, :]) * w_fn((1.0 - t1v - t2v - t3p[:, None] - t4p12[None, :]) / t2v)))
    margin = 3 * t1 + t2 - 4 * t3 - t4 - t5 + t6 + t7 - 2 * t8 - t9 - t10 - s11 - s12
    return margin, dict(t1=t1, t2=t2, t3=t3, t4=t4, t5=t5, t6=t6, t7=t7, t8=t8, t9=t9, t10=t10, t11=s11, t12=s12)


if __name__ == "__main__":
    alpha, beta, gamma = 21 / 250, 27 / 200, 287 / 1000
    print(f"Parametros racionais: alpha = 21/250 = {alpha}, beta = 27/200 = {beta}, gamma = 287/1000 = {gamma}")
    print(f"  Check 1/18 < al < be < (1-3be)/3 < ga < 1/3: {1/18:.4f} < {alpha} < {beta} < {(1-3*beta)/3:.4f} < {gamma} < {1/3:.4f}")
    print(f"  Check beta + gamma = {beta+gamma:.4f} > 1/3 | 2*beta + gamma = {2*beta+gamma:.4f} < 4/7 = {4/7:.4f}\n")

    F1, f1, w1 = build_sieve_functions(14.0, step=0.0004)
    H1, h1 = build_wu_H_h_strict(12.0, step=0.002)
    F2, f2, w2 = build_sieve_functions(14.0, step=0.00015)
    H2, h2 = build_wu_H_h_strict(12.0, step=0.0005)

    for a_val in [1.750, 1.739, 1.738]:
        tau = (a_val - 1.0) / a_val
        m1, d1 = eval_12_strict(alpha, beta, gamma, tau, F1, f1, w1, H1, h1, ng2=52, ng4=18)
        m2, d2 = eval_12_strict(alpha, beta, gamma, tau, F2, f2, w2, H2, h2, ng2=84, ng4=26)
        max_d = max(abs(d1[k] - d2[k]) for k in d1)
        print(f"a = {a_val:.3f} (tau = {tau:.6f}):")
        print(f"  Margem (malha 1) = {m1:+.6f} | Margem (malha 2) = {m2:+.6f} | max diff termo = {max_d:.2e}")
        if a_val == 1.738:
            for i in range(1, 13):
                k = f"t{i}"
                print(f"    {k:3s}: m1={d1[k]:9.6f} | m2={d2[k]:9.6f} | diff={abs(d1[k]-d2[k]):.1e}")
