import FormalConjectures.GreensOpenProblems.«60»

-- Reduction Green60.green_60.R1 of Ben Green's Open Problem 60
-- Credit: @ifeigen
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Solymosi's Hilbert-cube reduction for Ben Green's Open Problem 60

Ben Green's Open Problem 60 asks whether there is an absolute constant `c > 0` such that every
finite set `A ⊆ ℕ` of squares with `|A| ≥ 2` satisfies `|A + A| ≥ |A| ^ (1 + c)`.

Following Solymosi (2007) and Cilleruelo–Granville (2007), this reduction splits the problem into
its combinatorial and Diophantine halves:

* `H1` (combinatorial cube extraction, proved unconditionally in `Green60.green_60.R1.H1`): any
  nonempty finite set `A ⊆ ℕ` whose sumset `A + A` satisfies the iterative Cauchy–Schwarz threshold
  `(M + 2 * 4 ^ d + 1) * (2 * |A + A|) ^ (2 ^ d - 1) ≤ |A| ^ (2 ^ d)` contains a non-degenerate
  `d`-dimensional Hilbert cube step vector `0 < b 0 < ... < b (d - 1)` (with all `2 ^ d` subset
  sums distinct) translated by at least `M` bases in `A`.
* `H2` (open Diophantine core, implied by Bombieri–Lang on the general-type variety `V_d`, `d ≥ 4`):
  there exists a dimension `d ≥ 4` for which only finitely many primitive non-degenerate
  `d`-dimensional Hilbert cubes of squares exist in `ℕ`.

`main` reduces every cube of squares to its primitive form by dividing out prime-square common
factors (using that a prime dividing a square divides it twice), shows that same-step cubes with
distinct bases map injectively to primitive cubes, and combines the resulting large-`|A|` exponent
`1 / (2 * (2 ^ d - 1))` with the elementary small-`|A|` bound `|A + A| ≥ |A| + 1`.
-/

namespace OMA.R_Green60_green_60_R1

open scoped Pointwise

/-- Solymosi's combinatorial cube-extraction theorem: any nonempty finite set `A ⊆ ℕ` whose
sumset satisfies `(M + 2 * 4 ^ d + 1) * (2 * |A + A|) ^ (2 ^ d - 1) ≤ |A| ^ (2 ^ d)` contains
strictly increasing positive steps `b : Fin d → ℕ` with all `2 ^ d` subset sums distinct and at
least `M` bases `x` whose full translated Hilbert cubes lie in `A`. -/
def H1 : Prop :=
  ∀ (d M : ℕ) (A : Finset ℕ), 1 ≤ A.card →
    (M + 2 * 4 ^ d + 1) * (2 * (A + A).card) ^ (2 ^ d - 1) ≤ A.card ^ (2 ^ d) →
    ∃ (b : Fin d → ℕ) (X : Finset ℕ),
      (∀ i, 0 < b i) ∧
      StrictMono b ∧
      Function.Injective (fun S : Finset (Fin d) => ∑ i ∈ S, b i) ∧
      M ≤ X.card ∧
      ∀ x ∈ X, ∀ S : Finset (Fin d), x + ∑ i ∈ S, b i ∈ A

/-- Solymosi's Diophantine finiteness conjecture for squares: for some dimension `d ≥ 4`,
only finitely many primitive non-degenerate `d`-dimensional Hilbert cubes of squares exist
in `ℕ` (primitive meaning no prime divides the base and every step length). -/
def H2 : Prop :=
  ∃ d : ℕ, 4 ≤ d ∧
    Set.Finite { p : ℕ × (Fin d → ℕ) |
      (∀ i, 0 < p.2 i) ∧
      StrictMono p.2 ∧
      Function.Injective (fun S : Finset (Fin d) => ∑ i ∈ S, p.2 i) ∧
      (∀ q : ℕ, q.Prime → ¬ (q ∣ p.1 ∧ ∀ i, q ∣ p.2 i)) ∧
      ∀ S : Finset (Fin d), IsSquare (p.1 + ∑ i ∈ S, p.2 i) }

lemma prime_sq_dvd_of_isSquare {q n : ℕ} (hq : q.Prime) (hn : IsSquare n)
    (hdvd : q ∣ n) : q ^ 2 ∣ n := by
  rcases hn with ⟨r, rfl⟩
  have hqr : q ∣ r := (hq.dvd_mul.mp hdvd).elim id id
  rcases hqr with ⟨k, rfl⟩
  exact ⟨k * k, by ring⟩

lemma isSquare_div_prime_sq {q n : ℕ} (hq : q.Prime) (hn : IsSquare n)
    (hdvd : q ^ 2 ∣ n) : IsSquare (n / q ^ 2) := by
  rcases hn with ⟨r, rfl⟩
  have hqr : q ∣ r := by
    have hqrr : q ∣ r * r := dvd_trans ⟨q, by ring⟩ hdvd
    exact (hq.dvd_mul.mp hqrr).elim id id
  rcases hqr with ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  have hq2 : 0 < q ^ 2 := pow_pos hq.pos 2
  have heq : q * k * (q * k) = q ^ 2 * (k * k) := by ring
  rw [heq, Nat.mul_div_cancel_left _ hq2]

lemma exists_primitive_cube {d : ℕ} (hd : 0 < d) :
    ∀ (m : ℕ) (x : ℕ) (b : Fin d → ℕ),
      b ⟨0, hd⟩ = m →
      (∀ i, 0 < b i) →
      StrictMono b →
      Function.Injective (fun S : Finset (Fin d) => ∑ i ∈ S, b i) →
      (∀ S : Finset (Fin d), IsSquare (x + ∑ i ∈ S, b i)) →
      ∃ (t x' : ℕ) (b' : Fin d → ℕ),
        0 < t ∧
        x = t ^ 2 * x' ∧
        (∀ i, b i = t ^ 2 * b' i) ∧
        (∀ i, 0 < b' i) ∧
        StrictMono b' ∧
        Function.Injective (fun S : Finset (Fin d) => ∑ i ∈ S, b' i) ∧
        (∀ q : ℕ, q.Prime → ¬ (q ∣ x' ∧ ∀ i, q ∣ b' i)) ∧
        (∀ S : Finset (Fin d), IsSquare (x' + ∑ i ∈ S, b' i)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x b hm hbpos hbmono hbinj hsq
    by_cases hprim : ∀ q : ℕ, q.Prime → ¬ (q ∣ x ∧ ∀ i, q ∣ b i)
    · exact ⟨1, x, b, one_pos, by simp, fun _ => by simp, hbpos, hbmono, hbinj, hprim, hsq⟩
    · push Not at hprim
      rcases hprim with ⟨q, hq, hqx, hqb⟩
      have hq2x : q ^ 2 ∣ x := prime_sq_dvd_of_isSquare hq (by simpa using hsq ∅) hqx
      have hq2b : ∀ i, q ^ 2 ∣ b i := fun i => by
        have hsq_i : IsSquare (x + b i) := by simpa using hsq {i}
        have hq2_i : q ^ 2 ∣ x + b i := prime_sq_dvd_of_isSquare hq hsq_i (dvd_add hqx (hqb i))
        exact (Nat.dvd_add_right hq2x).mp hq2_i
      have hq2pos : 0 < q ^ 2 := pow_pos hq.pos 2
      have hq2gt1 : 1 < q ^ 2 := by nlinarith [hq.two_le]
      let x₁ : ℕ := x / q ^ 2
      let b₁ : Fin d → ℕ := fun i => b i / q ^ 2
      have hx_eq : x = q ^ 2 * x₁ := (Nat.mul_div_cancel' hq2x).symm
      have hb_eq : ∀ i, b i = q ^ 2 * b₁ i := fun i => (Nat.mul_div_cancel' (hq2b i)).symm
      have hm_lt : b₁ ⟨0, hd⟩ < m := by
        rw [← hm]
        exact Nat.div_lt_self (hbpos ⟨0, hd⟩) hq2gt1
      have hb1pos : ∀ i, 0 < b₁ i := fun i => by
        have hi := hbpos i
        rw [hb_eq i] at hi
        exact Nat.pos_of_mul_pos_left hi
      have hb1mono : StrictMono b₁ := fun i j hij => by
        have hlt := hbmono hij
        rw [hb_eq i, hb_eq j] at hlt
        exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
      have hb1inj : Function.Injective (fun S : Finset (Fin d) => ∑ i ∈ S, b₁ i) := by
        intro S₁ S₂ hS
        dsimp only at hS
        apply hbinj
        have hmul : ∑ i ∈ S₁, q ^ 2 * b₁ i = ∑ i ∈ S₂, q ^ 2 * b₁ i := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, hS]
        simpa only [← hb_eq] using hmul
      have hsq1 : ∀ S : Finset (Fin d), IsSquare (x₁ + ∑ i ∈ S, b₁ i) := fun S => by
        have hdvdS : q ^ 2 ∣ x + ∑ i ∈ S, b i := dvd_add hq2x (Finset.dvd_sum fun i _ => hq2b i)
        have heqS : x + ∑ i ∈ S, b i = q ^ 2 * (x₁ + ∑ i ∈ S, b₁ i) := by
          rw [hx_eq, mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => hb_eq i
        have hdiv : (x + ∑ i ∈ S, b i) / q ^ 2 = x₁ + ∑ i ∈ S, b₁ i := by
          rw [heqS, Nat.mul_div_cancel_left _ hq2pos]
        rw [← hdiv]
        exact isSquare_div_prime_sq hq (hsq S) hdvdS
      rcases ih (b₁ ⟨0, hd⟩) hm_lt x₁ b₁ rfl hb1pos hb1mono hb1inj hsq1 with
        ⟨t₁, x', b', ht1, hx1', hb1', hb'pos, hb'mono, hb'inj, hprim', hsq'⟩
      refine ⟨q * t₁, x', b', mul_pos hq.pos ht1, ?_, ?_, hb'pos, hb'mono, hb'inj, hprim', hsq'⟩
      · rw [hx_eq, hx1']; ring
      · intro i; rw [hb_eq i, hb1' i]; ring

lemma card_add_self_ge_succ (A : Finset ℕ) (hA : 2 ≤ A.card) :
    A.card + 1 ≤ (A + A).card := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.min' hne
  let b := A.max' hne
  have ha : a ∈ A := Finset.min'_mem A hne
  have hb : b ∈ A := Finset.max'_mem A hne
  have hab : a < b := by
    rcases lt_or_eq_of_le (Finset.min'_le A b hb) with hlt | heq
    · exact hlt
    · exfalso
      have hsub : A ⊆ {a} := fun x hx => by
        rw [Finset.mem_singleton]
        have h1 : a ≤ x := Finset.min'_le A x hx
        have h2 : x ≤ b := Finset.le_max' A x hx
        omega
      have hle1 : A.card ≤ 1 := by simpa using Finset.card_le_card hsub
      omega
  have hnotmem : b + b ∉ A.image (a + ·) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hx_eq⟩
    have hxb : x ≤ b := Finset.le_max' A x hx
    omega
  have hsub : insert (b + b) (A.image (a + ·)) ⊆ A + A := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | himg
    · exact Finset.add_mem_add hb hb
    · rcases Finset.mem_image.mp himg with ⟨x, hx, rfl⟩
      exact Finset.add_mem_add ha hx
  have hcard_ins : (insert (b + b) (A.image (a + ·))).card = A.card + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ (add_right_injective a)]
  rw [← hcard_ins]
  exact Finset.card_le_card hsub

theorem main : H1 → H2 → type_of% @Green60.green_60 := by
  intro h1 h2
  rcases h2 with ⟨d, hd4, hfin⟩
  have hd0 : 0 < d := by omega
  let R : ℕ := hfin.toFinset.card
  let M : ℕ := R + 1
  let K : ℕ := M + 2 * 4 ^ d + 1
  let m : ℕ := 2 ^ d - 1
  have h2d_ge : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm_pos : 0 < m := by omega
  have h2d_eq : 2 ^ d = m + 1 := by omega
  have hK_pos : 0 < K := by omega
  have hbound : ∀ (A : Finset ℕ), (∀ a ∈ A, IsSquare a) → 1 ≤ A.card →
      A.card ^ (2 ^ d) < K * (2 * (A + A).card) ^ m := by
    intro A hAsq hA1
    by_contra hnot
    push Not at hnot
    rcases h1 d M A hA1 hnot with ⟨b, X, hbpos, hbmono, hbinj, hXcard, hXmem⟩
    have hex : ∀ x : ℕ, x ∈ X →
        ∃ p : ℕ × (Fin d → ℕ), p ∈ hfin.toFinset ∧
          ∃ t : ℕ, 0 < t ∧ x = t ^ 2 * p.1 ∧ ∀ i, b i = t ^ 2 * p.2 i := by
      intro x hx
      have hsqx : ∀ S : Finset (Fin d), IsSquare (x + ∑ i ∈ S, b i) :=
        fun S => hAsq _ (hXmem x hx S)
      rcases exists_primitive_cube hd0 (b ⟨0, hd0⟩) x b rfl hbpos hbmono hbinj hsqx with
        ⟨t, x', b', ht, hx', hb', hb'pos, hb'mono, hb'inj, hprim', hsq'⟩
      refine ⟨(x', b'), hfin.mem_toFinset.mpr ⟨hb'pos, hb'mono, hb'inj, hprim', hsq'⟩,
        t, ht, hx', hb'⟩
    let Φ : ℕ → ℕ × (Fin d → ℕ) := fun x =>
      if hx : x ∈ X then Classical.choose (hex x hx) else (0, fun _ => 0)
    have hΦ_maps : Set.MapsTo Φ (X : Set ℕ) (hfin.toFinset : Set (ℕ × (Fin d → ℕ))) := by
      intro x hx
      have hx' : x ∈ X := hx
      simpa [Φ, hx'] using (Classical.choose_spec (hex x hx')).1
    have hΦ_inj : Set.InjOn Φ (X : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' : x₁ ∈ X := hx₁
      have hx₂' : x₂ ∈ X := hx₂
      have hspec₁ := Classical.choose_spec (hex x₁ hx₁')
      have hspec₂ := Classical.choose_spec (hex x₂ hx₂')
      have hp_eq : Classical.choose (hex x₁ hx₁') = Classical.choose (hex x₂ hx₂') := by
        simpa [Φ, hx₁', hx₂'] using heq
      rcases hspec₁.2 with ⟨t₁, _, hx1_eq, hb1_eq⟩
      rcases hspec₂.2 with ⟨t₂, _, hx2_eq, hb2_eq⟩
      have hpos0 : 0 < (Classical.choose (hex x₁ hx₁')).2 ⟨0, hd0⟩ :=
        (hfin.mem_toFinset.mp hspec₁.1).1 ⟨0, hd0⟩
      have hb0_eq : t₁ ^ 2 * (Classical.choose (hex x₁ hx₁')).2 ⟨0, hd0⟩ =
          t₂ ^ 2 * (Classical.choose (hex x₁ hx₁')).2 ⟨0, hd0⟩ := by
        rw [← hb1_eq ⟨0, hd0⟩, hb2_eq ⟨0, hd0⟩, hp_eq]
      have ht_eq : t₁ ^ 2 = t₂ ^ 2 := Nat.eq_of_mul_eq_mul_right hpos0 hb0_eq
      rw [hx1_eq, hx2_eq, ht_eq, hp_eq]
    have hle : X.card ≤ R := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
    omega
  let N₀ : ℕ := (K * 2 ^ m) ^ 2 + 2
  have hN₀_ge2 : 2 ≤ N₀ := by omega
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have hN₀_gt1 : (1 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 1 < N₀)
  let c₁ : ℝ := 1 / (2 * (m : ℝ))
  let c₂ : ℝ := Real.log (1 + 1 / (N₀ : ℝ)) / Real.log (N₀ : ℝ)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hc1_pos : 0 < c₁ := div_pos one_pos (mul_pos two_pos hm_rpos)
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos hN₀_gt1
  have hlog1_pos : 0 < Real.log (1 + 1 / (N₀ : ℝ)) := by
    apply Real.log_pos
    have : (0 : ℝ) < 1 / (N₀ : ℝ) := div_pos one_pos hN₀_pos
    linarith
  have hc2_pos : 0 < c₂ := div_pos hlog1_pos hlogN₀_pos
  refine ⟨min c₁ c₂, lt_min hc1_pos hc2_pos, ?_⟩
  intro A hAsq hA2
  have hn_ge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A.card)
  have hn_pos : (0 : ℝ) < (A.card : ℝ) := by linarith
  by_cases hlarge : N₀ ≤ A.card
  · have hstep1 : (A.card : ℝ) ^ (1 + min c₁ c₂) ≤ (A.card : ℝ) ^ (1 + c₁) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [min_le_left c₁ c₂])
    have hstep2 : (A.card : ℝ) ^ (1 + c₁) ≤ ((A + A).card : ℝ) := by
      have hnat : A.card ^ (m + 1) ≤ K * 2 ^ m * (A + A).card ^ m := by
        have hlt := hbound A hAsq (by omega)
        rw [h2d_eq, mul_pow] at hlt
        linarith
      have hreal : (A.card : ℝ) ^ (m + 1) ≤
          ((K : ℝ) * (2 : ℝ) ^ m) * ((A + A).card : ℝ) ^ m := by
        exact_mod_cast hnat
      let C : ℝ := (K : ℝ) * (2 : ℝ) ^ m
      have hC_pos : 0 < C := mul_pos (Nat.cast_pos.mpr hK_pos) (pow_pos two_pos m)
      have hC2_le : C ^ 2 ≤ (A.card : ℝ) := by
        have hCnat : (K * 2 ^ m) ^ 2 ≤ A.card := by omega
        have hCcast : ((K * 2 ^ m : ℕ) : ℝ) ^ 2 ≤ (A.card : ℝ) := by exact_mod_cast hCnat
        simpa [C] using hCcast
      have hC_le_sqrt : C ≤ (A.card : ℝ) ^ ((1 : ℝ) / 2) := by
        have hsq_le : C ^ 2 ≤ ((A.card : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast ((A.card : ℝ) ^ ((1 : ℝ) / 2)) 2,
              ← Real.rpow_mul hn_pos.le]
          norm_num
          exact hC2_le
        exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hn_pos.le _) hsq_le
      have hpow_le : ((A.card : ℝ) ^ (1 + c₁)) ^ m ≤ ((A + A).card : ℝ) ^ m := by
        have hexp : (1 + c₁) * (m : ℝ) = (m : ℝ) + (1 : ℝ) / 2 := by
          have hm_ne : (m : ℝ) ≠ 0 := hm_rpos.ne'
          dsimp [c₁]
          field_simp [hm_ne]
        have hmul_le : C * ((A.card : ℝ) ^ (1 + c₁)) ^ m ≤ C * ((A + A).card : ℝ) ^ m := by
          calc C * ((A.card : ℝ) ^ (1 + c₁)) ^ m
              = C * (A.card : ℝ) ^ ((1 + c₁) * (m : ℝ)) := by
                  rw [← Real.rpow_natCast ((A.card : ℝ) ^ (1 + c₁)) m,
                      ← Real.rpow_mul hn_pos.le]
            _ = C * ((A.card : ℝ) ^ (m : ℝ) * (A.card : ℝ) ^ ((1 : ℝ) / 2)) := by
                  rw [hexp, Real.rpow_add hn_pos]
            _ ≤ (A.card : ℝ) ^ ((1 : ℝ) / 2) *
                  ((A.card : ℝ) ^ (m : ℝ) * (A.card : ℝ) ^ ((1 : ℝ) / 2)) :=
                  mul_le_mul_of_nonneg_right hC_le_sqrt
                    (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _))
            _ = (A.card : ℝ) ^ (m : ℝ) *
                  ((A.card : ℝ) ^ ((1 : ℝ) / 2) * (A.card : ℝ) ^ ((1 : ℝ) / 2)) := by ring
            _ = (A.card : ℝ) ^ (m + 1) := by
                  rw [← Real.rpow_add hn_pos]
                  norm_num
                  exact (pow_succ _ _).symm
            _ ≤ C * ((A + A).card : ℝ) ^ m := hreal
        exact le_of_mul_le_mul_left hmul_le hC_pos
      exact le_of_pow_le_pow_left₀ hm_pos.ne' (Nat.cast_nonneg _) hpow_le
    exact le_trans hstep1 hstep2
  · push Not at hlarge
    have hstep1 : (A.card : ℝ) ^ (1 + min c₁ c₂) ≤ (A.card : ℝ) ^ (1 + c₂) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [min_le_right c₁ c₂])
    have hN₀c2 : (N₀ : ℝ) ^ c₂ = 1 + 1 / (N₀ : ℝ) := by
      rw [Real.rpow_def_of_pos hN₀_pos]
      have hmul : Real.log (N₀ : ℝ) * c₂ = Real.log (1 + 1 / (N₀ : ℝ)) := by
        dsimp [c₂]
        exact mul_div_cancel₀ _ hlogN₀_pos.ne'
      have hpos1 : (0 : ℝ) < 1 + 1 / (N₀ : ℝ) := by linarith [div_pos one_pos hN₀_pos]
      rw [hmul, Real.exp_log hpos1]
    have hstep2 : (A.card : ℝ) ^ (1 + c₂) ≤ (A.card : ℝ) + 1 := by
      have hn_le_N₀ : (A.card : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hlarge.le
      have hrc : (A.card : ℝ) ^ c₂ ≤ 1 + 1 / (N₀ : ℝ) := by
        calc (A.card : ℝ) ^ c₂ ≤ (N₀ : ℝ) ^ c₂ :=
              Real.rpow_le_rpow hn_pos.le hn_le_N₀ hc2_pos.le
          _ = 1 + 1 / (N₀ : ℝ) := hN₀c2
      have hdiv_le : (A.card : ℝ) / (N₀ : ℝ) ≤ 1 := (div_le_one hN₀_pos).mpr hn_le_N₀
      calc (A.card : ℝ) ^ (1 + c₂)
          = (A.card : ℝ) * (A.card : ℝ) ^ c₂ := by
              rw [Real.rpow_add hn_pos, Real.rpow_one]
        _ ≤ (A.card : ℝ) * (1 + 1 / (N₀ : ℝ)) := mul_le_mul_of_nonneg_left hrc hn_pos.le
        _ = (A.card : ℝ) + (A.card : ℝ) / (N₀ : ℝ) := by ring
        _ ≤ (A.card : ℝ) + 1 := by linarith
    have hstep3 : (A.card : ℝ) + 1 ≤ ((A + A).card : ℝ) := by
      exact_mod_cast card_add_self_ge_succ A hA2
    exact le_trans hstep1 (le_trans hstep2 hstep3)

end OMA.R_Green60_green_60_R1
