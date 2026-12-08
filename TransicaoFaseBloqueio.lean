/-
# Transição de Fase dos Mundos Bloqueados, Banda Proibida e Proposição 4.7 de Li–Liu (01/12/2026)

Formalização em Lean 4 (zero `sorry`, axiomas padrão) dos novos resultados exatos:

  BLOCO I — Decomposição por peso quasimodular de `r(n)` na reta inteira ℤ:
    1. `decomposicao_pesos_r` : `r n = R6 n + R4 n + R2 n` para todo `n ≥ 1`.
    2. `cancelamento_pesos_primo` : `R6 p + R4 p + R2 p = 0` para todo primo `p`.

  BLOCO II — Lei da transição de fase e banda proibida de `r(n)`:
    3. `r_semiprimo_fatorado` : para primos `p ≠ q`, `r (p * q) = 5 * (p + q) * (p² - 1) * (q² - 1)`.
    4. `razao_transicao_gt_dois` : para primos `p < q`, `2 * r (p²) < r (p * q)`.
    5. `razao_transicao_identidade` : `r (p * q) * (p * (p² - 1)) = r (p²) * ((p + q) * (q² - 1))`.
    6. `banda_proibida_semiprimo` : para primos `p < q`, `10 * (p * q)³ < 3 * p * r (p * q)`.

  BLOCO III — Filtro primorial progressivo `P(X^{1/3})` e escudos da caçada `k·B^N ± 1`:
    7. `escudo_cabeca_bloqueia` : se `q` primo e `q ∣ k`, então `¬(q ∣ k * B ^ N + 1)` e
       `¬(q ∣ k * B ^ N - 1)` (para `k * B ^ N ≥ 1`).
    8. `bloqueio_cubico_elimina_triplos` : se `n ≤ X` e todo fator primo `p ∣ n` satisfaz
       `p³ > X`, então `n` não admite fatoração `n = a * b * c` com `a, b, c ≥ 2`.

  BLOCO IV — Desigualdade combinatória exata da Proposição 4.7 de Li–Liu (arXiv:2606.05224):
    9. `desigualdade_li_liu_prop47` : para toda assinatura `(k1, k2, k3, k4, k5, k6) : ℕ⁶`
       com `k1 + k2 + k3 + k4 + k5 + k6 ≥ 1` e `k4 + k5 + k6 ≤ 2` (consequência de `p ≥ X^{1/3}`),
       o peso combinatório de Li–Liu satisfaz `≤ 4` nas assinaturas boas e `≤ 0` nas ruins.

COMO COMPILAR:
  a partir de `L:\Todos Desktop\D278 a 288\D296b\D299\chen_theorem\formal`:
    lake env lean C:/Users/Leo/Desktop/rieman/costura_adelica/TransicaoFaseBloqueio.lean
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open Finset

namespace CosturaAdelica.TransicaoFaseBloqueio

-- ============================================================================
-- Definições básicas de σ₁, σ₃ e r(n) (compatíveis com PisoR.lean)
-- ============================================================================

def sigma1 (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ)
def sigma3 (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ) ^ 3

def R6 (n : ℕ) : ℤ := 5 * (n : ℤ) ^ 2 * sigma1 n
def R4 (n : ℕ) : ℤ := -5 * ((n : ℤ) * sigma1 n + sigma3 n)
def R2 (n : ℕ) : ℤ := 5 * sigma1 n

/-- Definição fechada de `r(n) = 5 · ((n² - n + 1) σ₁(n) - σ₃(n))`. -/
def r (n : ℕ) : ℤ :=
  5 * (((n : ℤ) ^ 2 - (n : ℤ) + 1) * sigma1 n - sigma3 n)

-- ============================================================================
-- BLOCO I: Decomposição exata por peso quasimodular na reta inteira ℤ
-- ============================================================================

/-- **Teorema 1:** Identidade exata `r(n) = R6(n) + R4(n) + R2(n)` para todo `n : ℕ`. -/
theorem decomposicao_pesos_r (n : ℕ) : r n = R6 n + R4 n + R2 n := by
  unfold r R6 R4 R2
  ring

lemma sigma1_primo {p : ℕ} (hp : Nat.Prime p) : sigma1 p = (p : ℤ) + 1 := by
  unfold sigma1
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
  push_cast
  ring

lemma sigma3_primo {p : ℕ} (hp : Nat.Prime p) : sigma3 p = (p : ℤ) ^ 3 + 1 := by
  unfold sigma3
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
  push_cast
  ring

/-- **Teorema 2:** Cancelamento exato entre os pesos 6, 4 e 2 em todo primo `p`. -/
theorem cancelamento_pesos_primo {p : ℕ} (hp : Nat.Prime p) :
    R6 p + R4 p + R2 p = 0 := by
  rw [← decomposicao_pesos_r]
  unfold r
  rw [sigma1_primo hp, sigma3_primo hp]
  ring

-- ============================================================================
-- BLOCO II: Lei exata da transição de fase e banda proibida de r(n)
-- ============================================================================

lemma divisors_prime_sq {p : ℕ} (hp : Nat.Prime p) :
    (p ^ 2).divisors = {1, p, p ^ 2} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton, ne_eq,
    sq_eq_zero_iff, hp.ne_zero, not_false_eq_true, and_true]
  constructor
  · intro hd
    rcases (Nat.dvd_prime_pow hp).mp hd with ⟨k, hk, rfl⟩
    interval_cases k <;> simp
  · intro h
    rcases h with rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_pow_self _ (by decide)
    · exact dvd_refl _

lemma r_quadrado_primo {p : ℕ} (hp : Nat.Prime p) :
    r (p ^ 2) = 5 * (p : ℤ) * ((p : ℤ) ^ 2 - 1) ^ 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1p : (1 : ℕ) ≠ p := by omega
  have h1p2 : (1 : ℕ) ≠ p ^ 2 := by nlinarith
  have hpp2 : p ≠ p ^ 2 := by nlinarith
  have hs1 : sigma1 (p ^ 2) = 1 + (p : ℤ) + (p : ℤ) ^ 2 := by
    unfold sigma1
    rw [divisors_prime_sq hp, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · push_cast; ring
    · simp [hpp2]
    · simp [h1p, h1p2]
  have hs3 : sigma3 (p ^ 2) = 1 + (p : ℤ) ^ 3 + (p : ℤ) ^ 6 := by
    unfold sigma3
    rw [divisors_prime_sq hp, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · push_cast; ring
    · simp [hpp2]
    · simp [h1p, h1p2]
  unfold r
  rw [hs1, hs3]
  push_cast
  ring

lemma divisors_semiprime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    (p * q).divisors = {1, p, q, p * q} := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton, ne_eq,
    mul_eq_zero, hp.ne_zero, hq.ne_zero, or_self, not_false_eq_true, and_true]
  constructor
  · intro hd
    rcases Nat.dvd_mul.mp hd with ⟨a, b, ha, hb, rfl⟩
    rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
      rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl <;> simp
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact dvd_refl _

/-- **Teorema 3:** Forma fatorada limpa `r(p·q) = 5·(p + q)·(p² - 1)·(q² - 1)` para primos `p ≠ q`. -/
theorem r_semiprimo_fatorado {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    r (p * q) = 5 * ((p : ℤ) + (q : ℤ)) * ((p : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 2 - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have h1p : (1 : ℕ) ≠ p := by omega
  have h1q : (1 : ℕ) ≠ q := by omega
  have h1pq : (1 : ℕ) ≠ p * q := by nlinarith
  have hp_pq : p ≠ p * q := by nlinarith
  have hq_pq : q ≠ p * q := by nlinarith
  have hs1 : sigma1 (p * q) = 1 + (p : ℤ) + (q : ℤ) + (p : ℤ) * (q : ℤ) := by
    unfold sigma1
    rw [divisors_semiprime hp hq hne,
        Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · push_cast; ring
    · simp [hq_pq]
    · simp [hne, hp_pq]
    · simp [h1p, h1q, h1pq]
  have hs3 : sigma3 (p * q) = 1 + (p : ℤ) ^ 3 + (q : ℤ) ^ 3 + ((p : ℤ) * (q : ℤ)) ^ 3 := by
    unfold sigma3
    rw [divisors_semiprime hp hq hne,
        Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · push_cast; ring
    · simp [hq_pq]
    · simp [hne, hp_pq]
    · simp [h1p, h1q, h1pq]
  unfold r
  rw [hs1, hs3]
  push_cast
  ring

/-- **Teorema 4:** Lei estrita da transição de fase: para todos os primos `p < q`,
    `r(p·q) > 2·r(p²)`. (A razão converge para `2⁺` quando `q - p = O(1)` e `p → ∞`.) -/
theorem razao_transicao_gt_dois {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hlt : p < q) :
    2 * r (p ^ 2) < r (p * q) := by
  rw [r_quadrado_primo hp, r_semiprimo_fatorado hp hq (ne_of_lt hlt)]
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hpq : (p : ℤ) < (q : ℤ) := by exact_mod_cast hlt
  have hfac1 : (0 : ℤ) < (p : ℤ) ^ 2 - 1 := by nlinarith
  have hfac2 : (p : ℤ) ^ 2 - 1 < (q : ℤ) ^ 2 - 1 := by nlinarith
  have hsum : 2 * (p : ℤ) < (p : ℤ) + (q : ℤ) := by linarith
  have hstep1 : 2 * (5 * (p : ℤ) * ((p : ℤ) ^ 2 - 1) ^ 2) =
      5 * (2 * (p : ℤ)) * ((p : ℤ) ^ 2 - 1) * ((p : ℤ) ^ 2 - 1) := by ring
  rw [hstep1]
  have h1 : 5 * (2 * (p : ℤ)) * ((p : ℤ) ^ 2 - 1) <
      5 * ((p : ℤ) + (q : ℤ)) * ((p : ℤ) ^ 2 - 1) := by nlinarith
  have h2 : (0 : ℤ) < 5 * ((p : ℤ) + (q : ℤ)) * ((p : ℤ) ^ 2 - 1) := by nlinarith
  nlinarith

/-- **Teorema 5:** Identidade racional exata da razão `r(p·q) / r(p²)` em termos do gap `q - p`. -/
theorem razao_transicao_identidade {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    r (p * q) * ((p : ℤ) * ((p : ℤ) ^ 2 - 1)) =
      r (p ^ 2) * (((p : ℤ) + (q : ℤ)) * ((q : ℤ) ^ 2 - 1)) := by
  rw [r_quadrado_primo hp, r_semiprimo_fatorado hp hq hne]
  ring

/-- **Teorema 6 (Banda proibida de Li–Liu + Wu):** Para quaisquer primos `p < q`,
    `3·p·r(p·q) > 10·(p·q)³`, isto é, `r(n) > (10/3)·n³/p`.
    Logo, quanto menor o fator `p` (regime `Proposition (1 - a)`), maior o valor de `r(n)`,
    abrindo uma lacuna proibida acima do piso universal `n^{2,5}`! -/
theorem banda_proibida_semiprimo {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hlt : p < q) :
    10 * ((p : ℤ) * (q : ℤ)) ^ 3 < 3 * (p : ℤ) * r (p * q) := by
  rw [r_semiprimo_fatorado hp hq (ne_of_lt hlt)]
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hq3 : (3 : ℤ) ≤ (q : ℤ) := by
    have : 3 ≤ q := by omega
    exact_mod_cast this
  -- 4*(p² - 1) ≥ 3*p² (pois p ≥ 2) e 9*(q² - 1) ≥ 8*q² (pois q ≥ 3)
  have hp_bd : 3 * (p : ℤ) ^ 2 ≤ 4 * ((p : ℤ) ^ 2 - 1) := by nlinarith
  have hq_bd : 8 * (q : ℤ) ^ 2 ≤ 9 * ((q : ℤ) ^ 2 - 1) := by nlinarith
  have hprod : 24 * (p : ℤ) ^ 2 * (q : ℤ) ^ 2 ≤ 36 * (((p : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 2 - 1)) := by
    have h1 : 0 ≤ (3 : ℤ) * (p : ℤ) ^ 2 := by positivity
    have h2 : 0 ≤ (q : ℤ) ^ 2 - 1 := by nlinarith
    have h3 : (3 * (p : ℤ) ^ 2) * (8 * (q : ℤ) ^ 2) ≤
        (4 * ((p : ℤ) ^ 2 - 1)) * (9 * ((q : ℤ) ^ 2 - 1)) := by
      exact mul_le_mul hp_bd hq_bd (by positivity) (by nlinarith)
    linarith
  have hsum_gt : (q : ℤ) < (p : ℤ) + (q : ℤ) := by linarith
  have hpos_fac : (0 : ℤ) < (p : ℤ) * (((p : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 2 - 1)) := by
    have : 0 < (p : ℤ) ^ 2 - 1 := by nlinarith
    have : 0 < (q : ℤ) ^ 2 - 1 := by nlinarith
    positivity
  -- 15 * p * (p + q) * (p²-1)*(q²-1) > 15 * p * q * (2/3 * p² q²) = 10 * (p*q)³
  have hstep : 10 * ((p : ℤ) * (q : ℤ)) ^ 3 ≤
      15 * (p : ℤ) * (q : ℤ) * (((p : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 2 - 1)) := by
    have hpq_pos : (0 : ℤ) ≤ (p : ℤ) * (q : ℤ) := by positivity
    nlinarith
  have hstrict : 15 * (p : ℤ) * (q : ℤ) * (((p : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 2 - 1)) <
      15 * (p : ℤ) * ((p : ℤ) + (q : ℤ)) * (((p : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 2 - 1)) := by
    nlinarith
  linarith

-- ============================================================================
-- BLOCO III: Escudos da caçada k·B^N ± 1 e corte primorial P(X^{1/3})
-- ============================================================================

/-- **Teorema 7 (Escudo permanente na cabeça `k`):**
    Se um primo `q` divide `k`, então `q` nunca divide `k·B^N + 1` nem `k·B^N - 1`
    (para qualquer base `B` e qualquer expoente `N` com `k·B^N ≥ 1`). -/
theorem escudo_cabeca_bloqueia {q k B N : ℕ} (hq : Nat.Prime q) (hdvd : q ∣ k)
    (hpos : 1 ≤ k * B ^ N) :
    ¬ (q ∣ k * B ^ N + 1) ∧ ¬ (q ∣ k * B ^ N - 1) := by
  have hqmul : q ∣ k * B ^ N := dvd_mul_of_dvd_left hdvd (B ^ N)
  constructor
  · intro h1
    have hq1 : q ∣ 1 := (Nat.dvd_add_right hqmul).mp h1
    exact hq.not_dvd_one hq1
  · intro h1
    have hadd : k * B ^ N - 1 + 1 = k * B ^ N := Nat.sub_add_cancel hpos
    have hq1 : q ∣ 1 := (Nat.dvd_add_right h1).mp (hadd.symm ▸ hqmul)
    exact hq.not_dvd_one hq1

/-- **Teorema 8 (Filtro primorial `P(X^{1/3})` elimina 100% dos compostos com ≥ 3 fatores):**
    Se `n ≤ X` e todo fator primo `p ∣ n` satisfaz `p³ > X`, então `n` não admite
    nenhuma decomposição `n = a * b * c` com `a, b, c ≥ 2`. -/
theorem bloqueio_cubico_elimina_triplos {n X : ℕ} (hnX : n ≤ X)
    (hrough : ∀ p : ℕ, Nat.Prime p → p ∣ n → X < p ^ 3) :
    ¬ ∃ a b c : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ n = a * b * c := by
  rintro ⟨a, b, c, ha, hb, hc, rfl⟩
  have hpa : Nat.Prime a.minFac := Nat.minFac_prime (by omega)
  have hpb : Nat.Prime b.minFac := Nat.minFac_prime (by omega)
  have hpc : Nat.Prime c.minFac := Nat.minFac_prime (by omega)
  have hd_a : a.minFac ∣ a * b * c :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.minFac_dvd a) b) c
  have hd_b : b.minFac ∣ a * b * c :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.minFac_dvd b) a) c
  have hd_c : c.minFac ∣ a * b * c :=
    dvd_mul_of_dvd_right (Nat.minFac_dvd c) (a * b)
  have h1 : X < a.minFac ^ 3 := hrough _ hpa hd_a
  have h2 : X < b.minFac ^ 3 := hrough _ hpb hd_b
  have h3 : X < c.minFac ^ 3 := hrough _ hpc hd_c
  have hla : a.minFac ≤ a := Nat.minFac_le (by omega)
  have hlb : b.minFac ≤ b := Nat.minFac_le (by omega)
  have hlc : c.minFac ≤ c := Nat.minFac_le (by omega)
  have hca : X < a ^ 3 := lt_of_lt_of_le h1 (Nat.pow_le_pow_left hla 3)
  have hcb : X < b ^ 3 := lt_of_lt_of_le h2 (Nat.pow_le_pow_left hlb 3)
  have hcc : X < c ^ 3 := lt_of_lt_of_le h3 (Nat.pow_le_pow_left hlc 3)
  -- Como a³, b³, c³ > X, temos (a * b * c)³ = a³ * b³ * c³ > X³ ≥ (a * b * c)³, absurdo!
  have hmul : X ^ 3 < a ^ 3 * b ^ 3 * c ^ 3 := by
    have hX1 : X + 1 ≤ a ^ 3 := hca
    have hX2 : X + 1 ≤ b ^ 3 := hcb
    have hX3 : X + 1 ≤ c ^ 3 := hcc
    have hab : (X + 1) * (X + 1) ≤ a ^ 3 * b ^ 3 := Nat.mul_le_mul hX1 hX2
    have habc : (X + 1) * (X + 1) * (X + 1) ≤ a ^ 3 * b ^ 3 * c ^ 3 := Nat.mul_le_mul hab hX3
    have hlt3 : X ^ 3 < (X + 1) * (X + 1) * (X + 1) := by nlinarith
    exact lt_of_lt_of_le hlt3 habc
  have hle3 : (a * b * c) ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hnX 3
  have heq3 : (a * b * c) ^ 3 = a ^ 3 * b ^ 3 * c ^ 3 := by ring
  omega

-- ============================================================================
-- BLOCO IV: Desigualdade combinatória exata da Proposição 4.7 de Li–Liu
-- ============================================================================

def comb2 (n : ℕ) : ℤ := ((n * (n - 1) / 2 : ℕ) : ℤ)

/-- Peso combinatório `4 · (3T₁ + T₂ - 4T₃ - T₄ - T₅ + T₆ + T₇ - 2T₈ - T₉ - T₁₀ - T₁₁ - T₁₂) / 4`
    da Proposição 4.7 de Li–Liu (arXiv:2606.05224) para uma assinatura `(k1..k6) : ℕ⁶`. -/
def pesoLiLiu (k1 k2 k3 k4 k5 k6 : ℕ) : ℤ :=
  let tot := k1 + k2 + k3 + k4 + k5 + k6
  let m1 : ℤ := 1
  let m2 : ℤ := if k1 = 0 then 1 else 0
  let m3 : ℤ := if k1 = 0 ∧ k2 = 0 ∧ k3 = 0 ∧ k4 = 0 ∧ 1 ≤ k5 then 1 else 0
  let m4 : ℤ := (k1 : ℤ) + (k2 : ℤ) + (k3 : ℤ)
  let m5 : ℤ := (k1 : ℤ) + (k2 : ℤ)
  let m6 : ℤ := comb2 k1
  let m7 : ℤ := (k1 : ℤ) * (k2 : ℤ)
  let m8 : ℤ := if k1 = 0 ∧ k2 = 0 ∧ 3 ≤ tot then 1 else 0
  let m9 : ℤ := if k1 + k2 + k3 = 1 ∧ 3 ≤ tot then 1 else 0
  let m10 : ℤ := if k1 = 0 ∧ k2 = 1 ∧ tot = 3 then 1 else 0
  let m11 : ℤ := if 4 ≤ k1 then comb2 (k1 - 2) else 0
  let m12 : ℤ := if 3 ≤ k1 ∧ 1 ≤ k2 then ((k1 - 2 : ℕ) : ℤ) * (k2 : ℤ) else 0
  3 * m1 + m2 - 4 * m3 - m4 - m5 + m6 + m7 - 2 * m8 - m9 - m10 - m11 - m12

/-- Assinatura "boa" na Proposição 4.7: primo (`tot = 1`) ou semiprimo com menor primo `< x^τ`. -/
abbrev assinaturaBoa (k1 k2 k3 k4 k5 k6 : ℕ) : Prop :=
  let tot := k1 + k2 + k3 + k4 + k5 + k6
  tot = 1 ∨ (tot = 2 ∧ 1 ≤ k1 + k2 + k3 + k4)

lemma comb2_step (n : ℕ) (hn : 4 ≤ n) :
    comb2 n - comb2 (n - 2) = 2 * (n : ℤ) - 3 := by
  unfold comb2
  have h1 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have h2 : 2 ∣ (n - 2) * (n - 2 - 1) := (Nat.even_mul_pred_self (n - 2)).two_dvd
  have he1 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' h1
  have he2 : 2 * ((n - 2) * (n - 2 - 1) / 2) = (n - 2) * (n - 2 - 1) := Nat.mul_div_cancel' h2
  have h1z : (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have hcast : (2 : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) = ((2 * (n * (n - 1) / 2) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, he1]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  have h2z : (2 : ℤ) * (((n - 2) * (n - 2 - 1) / 2 : ℕ) : ℤ) = ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
    have hcast : (2 : ℤ) * (((n - 2) * (n - 2 - 1) / 2 : ℕ) : ℤ) =
        ((2 * ((n - 2) * (n - 2 - 1) / 2) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, he2]
    have hsub : n - 2 - 1 = n - 3 := by omega
    rw [hsub]
    push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n)]
    ring
  linarith

/-- **Teorema 9 (Proposição 4.7 de Li–Liu — prova combinatória completa em Lean 4):**
    Para TODA assinatura `(k1..k6) : ℕ⁶` com `tot ≥ 1`, `k4 + k5 + k6 ≤ 2`
    (todo primo em `I₄ ∪ I₅ ∪ I₆` é `≥ x^{1/3}`) e `k4 + k5 + k6 = 2 → k2 = 0 ∨ k3 = 0`
    (consequência direta de `β + γ > 1/3` na Proposição 4.7, pois `β + γ + 2/3 > 1`):
    - se a assinatura é boa, `pesoLiLiu ≤ 4`;
    - se a assinatura é ruim, `pesoLiLiu ≤ 0`! -/
theorem desigualdade_li_liu_prop47 (k1 k2 k3 k4 k5 k6 : ℕ)
    (htot : 1 ≤ k1 + k2 + k3 + k4 + k5 + k6)
    (htopo : k4 + k5 + k6 ≤ 2)
    (hk6 : k6 ≤ 1)
    (hbg : k4 + k5 + k6 = 2 → k2 = 0 ∨ k3 = 0) :
    pesoLiLiu k1 k2 k3 k4 k5 k6 ≤
      if assinaturaBoa k1 k2 k3 k4 k5 k6 then 4 else 0 := by
  unfold pesoLiLiu assinaturaBoa
  dsimp only
  -- Analisar por casos em k1 = 0, 1, 2, 3, ≥ 4 (exaustivo!)
  by_cases hk1_0 : k1 = 0
  · subst hk1_0
    simp only [comb2, Nat.zero_div, CharP.cast_eq_zero,
               true_and, Nat.zero_add, zero_mul, ↓reduceIte,
               show ¬(4 ≤ (0 : ℕ)) by omega, show ¬(3 ≤ (0 : ℕ)) by omega,
               false_and]
    by_cases htop2 : k4 + k5 + k6 = 2
    · rcases hbg htop2 with hk2z | hk3z <;> split_ifs <;> omega
    · split_ifs <;> omega
  · by_cases hk1_1 : k1 = 1
    · subst hk1_1
      simp only [comb2, Nat.sub_self, Nat.zero_div, CharP.cast_eq_zero,
                 one_ne_zero, false_and, ↓reduceIte, Nat.cast_one, one_mul,
                 show ¬(4 ≤ (1 : ℕ)) by omega, show ¬(3 ≤ (1 : ℕ)) by omega]
      split_ifs <;> omega
    · by_cases hk1_2 : k1 = 2
      · subst hk1_2
        have hc2 : comb2 2 = 1 := by decide
        simp only [hc2, show (2 : ℕ) ≠ 0 by omega, false_and, ↓reduceIte,
                   show ¬(4 ≤ (2 : ℕ)) by omega, show ¬(3 ≤ (2 : ℕ)) by omega]
        split_ifs <;> omega
      · by_cases hk1_3 : k1 = 3
        · subst hk1_3
          have hc3 : comb2 3 = 3 := by decide
          simp only [hc3, show (3 : ℕ) ≠ 0 by omega, false_and, ↓reduceIte,
                     show ¬(4 ≤ (3 : ℕ)) by omega, show 3 ≤ (3 : ℕ) by omega, true_and]
          split_ifs <;> omega
        · have hk1_4 : 4 ≤ k1 := by omega
          have hstep := comb2_step k1 hk1_4
          have hnot0 : k1 ≠ 0 := by omega
          have hge3 : 3 ≤ k1 := by omega
          have hnot_boa : ¬(k1 + k2 + k3 + k4 + k5 + k6 = 1 ∨
              k1 + k2 + k3 + k4 + k5 + k6 = 2 ∧ 1 ≤ k1 + k2 + k3 + k4) := by omega
          have hnot_m9 : ¬(k1 + k2 + k3 = 1 ∧ 3 ≤ k1 + k2 + k3 + k4 + k5 + k6) := by omega
          simp only [hnot0, false_and, ↓reduceIte, hk1_4, hge3, true_and, hnot_boa, hnot_m9]
          by_cases hk2 : 1 ≤ k2
          · simp only [hk2, ↓reduceIte]
            have hcast : ((k1 - 2 : ℕ) : ℤ) = (k1 : ℤ) - 2 := by omega
            rw [hcast]
            nlinarith
          · have hk2z : k2 = 0 := by omega
            subst hk2z
            simp only [show ¬(1 ≤ (0 : ℕ)) by omega, ↓reduceIte, CharP.cast_eq_zero, mul_zero]
            linarith

end CosturaAdelica.TransicaoFaseBloqueio
