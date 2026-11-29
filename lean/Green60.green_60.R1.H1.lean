import OMAReductions.R_Green60_green_60_R1

/-!
# Unconditional proof of Solymosi's combinatorial cube-extraction theorem (Green60 R1.H1)

Proves `OMA.R_Green60_green_60_R1.H1`: any nonempty finite set `A ⊆ ℕ` whose sumset `A + A`
satisfies `(M + 2 * 4 ^ d + 1) * (2 * |A + A|) ^ (2 ^ d - 1) ≤ |A| ^ (2 ^ d)` contains strictly
increasing positive steps `0 < b 0 < ... < b (d - 1)` with all `2 ^ d` subset sums distinct and
at least `M` bases `x` whose full translated Hilbert cubes lie in `A`.

Method:
1. Relate the additive energy `E(X)` of any `X ⊆ A` to `|X + X|` via Cauchy–Schwarz (`|X|^4 ≤
   |A + A| * E(X)`) and to positive shift intersections `X_b = {x ∈ X | x + b ∈ X}` via
   `E(X) = |X|^2 + 2 * ∑_{b > 0} |X_b|^2` and `2 * ∑_{b > 0} |X_b| ≤ |X|^2`.
2. Exclude any forbidden shift set `Bad` to extract `b > 0`, `b ∉ Bad` with
   `|X|^2 ≤ |A + A| * (|X_b| + 2 * |Bad| + 1)`.
3. Iterate `d` times, setting `Bad_j` to all differences of subset sums of `{b_0, ..., b_{j-1}}`
   (`|Bad_j| ≤ 4 ^ j`), preserving `|X_j| * (2 * |A + A|) ^ (2 ^ j - 1) ≥ |A| ^ (2 ^ j)`.
4. Sort the extracted pairwise-distinct positive steps into strictly increasing order while
   preserving subset-sum injectivity and translated-cube membership.
-/

namespace OMA.Green60R1H1

open scoped Pointwise

private lemma card_le_card_add_self {A : Finset ℕ} (hA : 1 ≤ A.card) :
    A.card ≤ (A + A).card := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hsub : A.image (a + ·) ⊆ A + A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.add_mem_add ha hx
  calc A.card = (A.image (a + ·)).card := (Finset.card_image_of_injective A (add_right_injective a)).symm
    _ ≤ (A + A).card := Finset.card_le_card hsub

private lemma cauchy_schwarz_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
    have h1 : ∀ i, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
        ∑ j ∈ s, (f j : ℤ) ^ 2 := by
      intro i
      calc ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2
          = ∑ j ∈ s, ((f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2) :=
              Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ _j ∈ s, (f i : ℤ) ^ 2) - (∑ j ∈ s, 2 * (f i : ℤ) * (f j : ℤ)) +
              ∑ j ∈ s, (f j : ℤ) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
              ∑ j ∈ s, (f j : ℤ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h2 : ∑ i ∈ s, ((s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
        ∑ j ∈ s, (f j : ℤ) ^ 2) =
        (s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) -
        2 * (∑ i ∈ s, (f i : ℤ)) * (∑ j ∈ s, (f j : ℤ)) +
        (s.card : ℤ) * (∑ j ∈ s, (f j : ℤ) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      congr 2
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    calc ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2
        = ∑ i ∈ s, ((s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
            ∑ j ∈ s, (f j : ℤ) ^ 2) := Finset.sum_congr rfl fun i _ => h1 i
      _ = (s.card : ℤ) * (∑ i ∈ s, (f i : ℤ) ^ 2) -
            2 * (∑ i ∈ s, (f i : ℤ)) * (∑ j ∈ s, (f j : ℤ)) +
            (s.card : ℤ) * (∑ j ∈ s, (f j : ℤ) ^ 2) := h2
      _ = 2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by ring
  have hZ : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 := by linarith
  exact_mod_cast hZ

private lemma card_energy_ge (X : Finset ℕ) :
    X.card ^ 4 ≤ (X + X).card *
      (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  let r : ℕ → ℕ := fun s => ((X ×ˢ X).filter (fun p => p.1 + p.2 = s)).card
  have hsum_r : ∑ s ∈ X + X, r s = X.card ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := X ×ˢ X) (t := X + X)
      (f := fun p : ℕ × ℕ => p.1 + p.2)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        exact Finset.add_mem_add h1 h2)
    rw [Finset.card_product, ← sq] at hfib
    simpa [r] using hfib.symm
  have hQ_eq :
      (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
      ∑ s ∈ X + X, (r s) ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2))
      (t := X + X)
      (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2)
      (fun q hq => by
        have hmem := (Finset.mem_filter.mp hq).1
        rcases Finset.mem_product.mp (Finset.mem_product.mp hmem).1 with ⟨h1, h2⟩
        exact Finset.add_mem_add h1 h2)
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hset :
        (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).filter
          (fun q => q.1.1 + q.1.2 = s) =
        ((X ×ˢ X).filter (fun p => p.1 + p.2 = s)) ×ˢ
          ((X ×ˢ X).filter (fun p => p.1 + p.2 = s)) := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hp, hq⟩, heq⟩, hps⟩
        exact ⟨⟨hp, hps⟩, ⟨hq, heq.symm.trans hps⟩⟩
      · rintro ⟨⟨hp, hps⟩, ⟨hq, hqs⟩⟩
        exact ⟨⟨⟨hp, hq⟩, hps.trans hqs.symm⟩, hps⟩
    rw [hset, Finset.card_product, sq]
  rw [hQ_eq]
  have hcs := cauchy_schwarz_nat (X + X) r
  rw [hsum_r] at hcs
  have h4 : (X.card ^ 2) ^ 2 = X.card ^ 4 := by ring
  rwa [h4] at hcs

private lemma two_mul_sum_shifts_le (X : Finset ℕ) :
    2 * ∑ b ∈ ((X ×ˢ X).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2),
      (X.filter (fun x => x + b ∈ X)).card ≤ X.card ^ 2 := by
  let P := (X ×ˢ X).filter (fun p => p.2 < p.1)
  let D := P.image (fun p => p.1 - p.2)
  have hsum : ∑ b ∈ D, (X.filter (fun x => x + b ∈ X)).card = P.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := P) (t := D)
      (f := fun p : ℕ × ℕ => p.1 - p.2) (fun p hp => Finset.mem_image_of_mem _ hp)
    rw [hfib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbpos : 0 < b := by
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      have hlt := (Finset.mem_filter.mp hp).2
      omega
    refine Finset.card_bij (fun x _ => (x + b, x)) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, hxbX⟩
      simp only [P, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hxbX, hxX⟩, by omega⟩, by omega⟩
    · intro x₁ _ x₂ _ h
      exact (Prod.mk.inj h).2
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨⟨hp1, hp2⟩, hlt⟩, hsub⟩
      refine ⟨p.2, Finset.mem_filter.mpr ⟨hp2, ?_⟩, ?_⟩
      · have : p.2 + b = p.1 := by omega
        rwa [this]
      · exact Prod.ext (by omega) rfl
  rw [hsum]
  let P' := (X ×ˢ X).filter (fun p => p.1 < p.2)
  have hdisj : Disjoint P P' := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hp').2
    omega
  have hcard_eq : P.card = P'.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [P, P', Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      simp only [P, P', Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have hsub : P ∪ P' ⊆ X ×ˢ X :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle : (P ∪ P').card ≤ (X ×ˢ X).card := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ← hcard_eq, ← two_mul,
      Finset.card_product, ← sq] at hle
  exact hle

private lemma energy_eq_diag_add_two_mul_shifts (X : Finset ℕ) :
    (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
      X.card ^ 2 + 2 * ∑ b ∈ ((X ×ˢ X).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2),
        (X.filter (fun x => x + b ∈ X)).card ^ 2 := by
  let Q := ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  let Qeq := Q.filter (fun q => q.1.1 = q.2.1)
  let Qgt := Q.filter (fun q => q.2.1 < q.1.1)
  let Qlt := Q.filter (fun q => q.1.1 < q.2.1)
  let D := ((X ×ˢ X).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2)
  have hQ_union : Q = Qeq ∪ (Qgt ∪ Qlt) := by
    ext q
    simp only [Qeq, Qgt, Qlt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq
      rcases lt_trichotomy q.1.1 q.2.1 with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨hq, hlt⟩)
      · exact Or.inl ⟨hq, heq⟩
      · exact Or.inr (Or.inl ⟨hq, hgt⟩)
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hd1 : Disjoint Qeq (Qgt ∪ Qlt) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have heq := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hgt | hlt
    · have := (Finset.mem_filter.mp hgt).2; omega
    · have := (Finset.mem_filter.mp hlt).2; omega
  have hd2 : Disjoint Qgt Qlt := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hQeq_card : Qeq.card = X.card ^ 2 := by
    have hbij : Qeq.card = (X ×ˢ X).card := by
      refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
      · intro q hq
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
      · intro q₁ hq₁ q₂ hq₂ h1
        have heq₁ := (Finset.mem_filter.mp hq₁).2
        have hsum₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
        have heq₂ := (Finset.mem_filter.mp hq₂).2
        have hsum₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
        have hq1_2 : q₁.2 = q₁.1 := Prod.ext heq₁.symm (by omega)
        have hq2_2 : q₂.2 = q₂.1 := Prod.ext heq₂.symm (by omega)
        exact Prod.ext h1 (by rw [hq1_2, hq2_2, h1])
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        refine ⟨(p, p), ?_, rfl⟩
        simp [Qeq, Q, hp1, hp2]
    rw [hbij, Finset.card_product, sq]
  have hQlt_card : Qlt.card = Qgt.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      simp only [Qlt, Qgt, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, hq.1.2.symm⟩, hq.2⟩
    · intro q₁ _ q₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro q hq
      simp only [Qlt, Qgt, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨(q.2, q.1), ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, hq.1.2.symm⟩, hq.2⟩, rfl⟩
  have hQgt_card : Qgt.card = ∑ b ∈ D, (X.filter (fun x => x + b ∈ X)).card ^ 2 := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := Qgt) (t := D)
      (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 - q.2.1)
      (fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨hqQ, hlt⟩
        rcases Finset.mem_filter.mp hqQ with ⟨hqP, _⟩
        rcases Finset.mem_product.mp hqP with ⟨hq1, hq2⟩
        rcases Finset.mem_product.mp hq1 with ⟨h11, _⟩
        rcases Finset.mem_product.mp hq2 with ⟨h21, _⟩
        refine Finset.mem_image.mpr ⟨(q.1.1, q.2.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨h11, h21⟩, hlt⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbpos : 0 < b := by
      rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
      have hlt := (Finset.mem_filter.mp hp).2
      omega
    let sh := X.filter (fun x => x + b ∈ X)
    have hbij : (Qgt.filter (fun q => q.1.1 - q.2.1 = b)).card = (sh ×ˢ sh).card := by
      refine Finset.card_bij (fun q _ => (q.2.1, q.1.2)) ?_ ?_ ?_
      · intro q hq
        simp only [Qgt, Q, sh, Finset.mem_filter, Finset.mem_product] at hq ⊢
        rcases hq with ⟨⟨⟨⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩, hsum⟩, hlt⟩, hsub⟩
        have h11_eq : q.2.1 + b = q.1.1 := by omega
        have h22_eq : q.1.2 + b = q.2.2 := by omega
        exact ⟨⟨h21, h11_eq.symm ▸ h11⟩, ⟨h12, h22_eq.symm ▸ h22⟩⟩
      · intro q₁ hq₁ q₂ hq₂ h
        simp only [Qgt, Q, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
        have h21 : q₁.2.1 = q₂.2.1 := (Prod.mk.inj h).1
        have h12 : q₁.1.2 = q₂.1.2 := (Prod.mk.inj h).2
        have h11 : q₁.1.1 = q₂.1.1 := by omega
        have h22 : q₁.2.2 = q₂.2.2 := by omega
        exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
      · intro r hr
        simp only [sh, Finset.mem_product, Finset.mem_filter] at hr
        rcases hr with ⟨⟨hr1, hr1b⟩, ⟨hr2, hr2b⟩⟩
        refine ⟨((r.1 + b, r.2), (r.1, r.2 + b)), ?_, rfl⟩
        simp only [Qgt, Q, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨⟨⟨hr1b, hr2⟩, ⟨hr1, hr2b⟩⟩, by omega⟩, by omega⟩, by omega⟩
    rw [hbij, Finset.card_product, sq]
  change Q.card = X.card ^ 2 + 2 * ∑ b ∈ D, (X.filter (fun x => x + b ∈ X)).card ^ 2
  rw [hQ_union, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      hQeq_card, hQlt_card, ← two_mul, hQgt_card]

private lemma exists_good_shift {X A Bad : Finset ℕ} (hXA : X ⊆ A)
    (hbig : (2 * Bad.card + 1) * (A + A).card < X.card ^ 2) :
    ∃ b : ℕ, 0 < b ∧ b ∉ Bad ∧
      X.card ^ 2 ≤ (A + A).card * ((X.filter (fun x => x + b ∈ X)).card + 2 * Bad.card + 1) := by
  let S := (A + A).card
  let D := ((X ×ˢ X).filter (fun p => p.2 < p.1)).image (fun p => p.1 - p.2)
  let G := D \ Bad
  let sh : ℕ → Finset ℕ := fun b => X.filter (fun x => x + b ∈ X)
  have hXpos : 0 < X.card ^ 2 := by omega
  have hsubAA : X + X ⊆ A + A := Finset.add_subset_add hXA hXA
  have hcardAA : (X + X).card ≤ S := Finset.card_le_card hsubAA
  have hE_ge : X.card ^ 4 ≤ S * (X.card ^ 2 + 2 * ∑ b ∈ D, (sh b).card ^ 2) := by
    have h1 := card_energy_ge X
    rw [energy_eq_diag_add_two_mul_shifts X] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ hcardAA)
  have hsplit : ∑ b ∈ D, (sh b).card ^ 2 =
      (∑ b ∈ D ∩ Bad, (sh b).card ^ 2) + (∑ b ∈ G, (sh b).card ^ 2) := by
    have hdu : D = (D ∩ Bad) ∪ G := by
      ext x
      simp only [G, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (D ∩ Bad) G := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    conv_lhs => rw [hdu]
    exact Finset.sum_union hdisj
  have hbad_le : ∑ b ∈ D ∩ Bad, (sh b).card ^ 2 ≤ Bad.card * X.card ^ 2 := by
    calc ∑ b ∈ D ∩ Bad, (sh b).card ^ 2
        ≤ ∑ _b ∈ D ∩ Bad, X.card ^ 2 :=
            Finset.sum_le_sum fun b _ => Nat.pow_le_pow_left (Finset.card_filter_le X _) 2
      _ = (D ∩ Bad).card * X.card ^ 2 := by simp
      _ ≤ Bad.card * X.card ^ 2 :=
            Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
  have hGne : G.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsumD : ∑ b ∈ D, (sh b).card ^ 2 ≤ Bad.card * X.card ^ 2 := by
      rw [hsplit, hempty, Finset.sum_empty, add_zero]
      exact hbad_le
    have hE_le : X.card ^ 2 + 2 * ∑ b ∈ D, (sh b).card ^ 2 ≤ (2 * Bad.card + 1) * X.card ^ 2 := by
      nlinarith
    have hcontra : X.card ^ 2 * X.card ^ 2 ≤ ((2 * Bad.card + 1) * S) * X.card ^ 2 := by
      calc X.card ^ 2 * X.card ^ 2 = X.card ^ 4 := by ring
        _ ≤ S * (X.card ^ 2 + 2 * ∑ b ∈ D, (sh b).card ^ 2) := hE_ge
        _ ≤ S * ((2 * Bad.card + 1) * X.card ^ 2) := Nat.mul_le_mul_left S hE_le
        _ = ((2 * Bad.card + 1) * S) * X.card ^ 2 := by ring
    have hle := Nat.le_of_mul_le_mul_right hcontra hXpos
    dsimp only [S] at hle
    omega
  obtain ⟨b, hbG, hbmax⟩ := Finset.exists_max_image G (fun c => (sh c).card) hGne
  have hbD : b ∈ D := (Finset.mem_sdiff.mp hbG).1
  have hbNotBad : b ∉ Bad := (Finset.mem_sdiff.mp hbG).2
  have hbpos : 0 < b := by
    rcases Finset.mem_image.mp hbD with ⟨p, hp, rfl⟩
    have hlt := (Finset.mem_filter.mp hp).2
    omega
  have hG_le : 2 * ∑ c ∈ G, (sh c).card ^ 2 ≤ (sh b).card * X.card ^ 2 := by
    have h1 : ∑ c ∈ G, (sh c).card ^ 2 ≤ (sh b).card * ∑ c ∈ G, (sh c).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      rw [sq]
      exact Nat.mul_le_mul_right _ (hbmax c hc)
    have h2 : ∑ c ∈ G, (sh c).card ≤ ∑ c ∈ D, (sh c).card :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have h3 : 2 * ∑ c ∈ D, (sh c).card ≤ X.card ^ 2 := two_mul_sum_shifts_le X
    calc 2 * ∑ c ∈ G, (sh c).card ^ 2
        ≤ 2 * ((sh b).card * ∑ c ∈ G, (sh c).card) := Nat.mul_le_mul_left 2 h1
      _ = (sh b).card * (2 * ∑ c ∈ G, (sh c).card) := by ring
      _ ≤ (sh b).card * (2 * ∑ c ∈ D, (sh c).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h2)
      _ ≤ (sh b).card * X.card ^ 2 := Nat.mul_le_mul_left _ h3
  have hE_le : X.card ^ 2 + 2 * ∑ c ∈ D, (sh c).card ^ 2 ≤
      ((sh b).card + 2 * Bad.card + 1) * X.card ^ 2 := by
    rw [hsplit, mul_add]
    nlinarith [hbad_le, hG_le]
  have hmul : X.card ^ 2 * X.card ^ 2 ≤ (S * ((sh b).card + 2 * Bad.card + 1)) * X.card ^ 2 := by
    calc X.card ^ 2 * X.card ^ 2 = X.card ^ 4 := by ring
      _ ≤ S * (X.card ^ 2 + 2 * ∑ c ∈ D, (sh c).card ^ 2) := hE_ge
      _ ≤ S * (((sh b).card + 2 * Bad.card + 1) * X.card ^ 2) := Nat.mul_le_mul_left S hE_le
      _ = (S * ((sh b).card + 2 * Bad.card + 1)) * X.card ^ 2 := by ring
  exact ⟨b, hbpos, hbNotBad, Nat.le_of_mul_le_mul_right hmul hXpos⟩

private lemma subset_sum_snoc_injective {j : ℕ} {b : Fin j → ℕ} {bj : ℕ}
    (hinj : Function.Injective (fun S : Finset (Fin j) => ∑ i ∈ S, b i))
    (hbj_pos : 0 < bj)
    (hbj_not_bad : bj ∉
      ((Finset.univ : Finset (Finset (Fin j))) ×ˢ (Finset.univ : Finset (Finset (Fin j)))).image
        (fun p => (∑ i ∈ p.1, b i) - (∑ i ∈ p.2, b i))) :
    Function.Injective (fun S : Finset (Fin (j + 1)) => ∑ i ∈ S, Fin.snoc b bj i) := by
  let b' : Fin (j + 1) → ℕ := Fin.snoc b bj
  let splitSum : Finset (Fin (j + 1)) → Finset (Fin j) :=
    fun S => Finset.univ.filter (fun i : Fin j => i.castSucc ∈ S)
  have hdecomp : ∀ S : Finset (Fin (j + 1)),
      ∑ i ∈ S, b' i =
        (∑ i ∈ splitSum S, b i) + (if Fin.last j ∈ S then bj else 0) := by
    intro S
    have hsplit : ∑ i ∈ S, b' i = ∑ i : Fin (j + 1), if i ∈ S then b' i else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsplit, Fin.sum_univ_castSucc]
    have hleft :
        ∑ i : Fin j, (if i.castSucc ∈ S then b' i.castSucc else 0) =
        ∑ i ∈ splitSum S, b i := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [b']
    rw [hleft]
    simp [b']
  have hmem_bad : ∀ T₁ T₂ : Finset (Fin j),
      (∑ i ∈ T₁, b i) - (∑ i ∈ T₂, b i) ∈
        ((Finset.univ : Finset (Finset (Fin j))) ×ˢ (Finset.univ : Finset (Finset (Fin j)))).image
          (fun p => (∑ i ∈ p.1, b i) - (∑ i ∈ p.2, b i)) := by
    intro T₁ T₂
    exact Finset.mem_image.mpr ⟨(T₁, T₂), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  intro S₁ S₂ hsum
  dsimp only at hsum
  change ∑ i ∈ S₁, b' i = ∑ i ∈ S₂, b' i at hsum
  have hd1 := hdecomp S₁
  have hd2 := hdecomp S₂
  rw [hd1, hd2] at hsum
  by_cases h1 : Fin.last j ∈ S₁ <;> by_cases h2 : Fin.last j ∈ S₂
  · simp only [h1, h2, ↓reduceIte] at hsum
    have hT : splitSum S₁ = splitSum S₂ := hinj (Nat.add_right_cancel hsum)
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [h1, h2]
    · have := Finset.ext_iff.mp hT i
      simpa [splitSum] using this
  · simp only [h1, h2, ↓reduceIte, add_zero] at hsum
    exfalso
    have hbj_eq : bj = (∑ i ∈ splitSum S₂, b i) - (∑ i ∈ splitSum S₁, b i) := by omega
    exact hbj_not_bad (hbj_eq ▸ hmem_bad (splitSum S₂) (splitSum S₁))
  · simp only [h1, h2, ↓reduceIte, add_zero] at hsum
    exfalso
    have hbj_eq : bj = (∑ i ∈ splitSum S₁, b i) - (∑ i ∈ splitSum S₂, b i) := by omega
    exact hbj_not_bad (hbj_eq ▸ hmem_bad (splitSum S₁) (splitSum S₂))
  · simp only [h1, h2, ↓reduceIte, add_zero] at hsum
    have hT : splitSum S₁ = splitSum S₂ := hinj hsum
    ext x
    refine Fin.lastCases ?_ (fun i => ?_) x
    · simp [h1, h2]
    · have := Finset.ext_iff.mp hT i
      simpa [splitSum] using this

private lemma iterative_extraction {d M : ℕ} {A : Finset ℕ} (hA1 : 1 ≤ A.card)
    (hthresh : (M + 2 * 4 ^ d + 1) * (2 * (A + A).card) ^ (2 ^ d - 1) ≤ A.card ^ (2 ^ d)) :
    ∀ j : ℕ, j ≤ d →
      ∃ (b : Fin j → ℕ) (X : Finset ℕ),
        X ⊆ A ∧
        Function.Injective (fun S : Finset (Fin j) => ∑ i ∈ S, b i) ∧
        (∀ x ∈ X, ∀ S : Finset (Fin j), x + ∑ i ∈ S, b i ∈ A) ∧
        A.card ^ (2 ^ j) ≤ X.card * (2 * (A + A).card) ^ (2 ^ j - 1) := by
  let S := (A + A).card
  have hN_le_S : A.card ≤ S := card_le_card_add_self hA1
  have hS_pos : 0 < S := by omega
  have h2S_pos : 0 < 2 * S := by omega
  have hN_le_2S : A.card ≤ 2 * S := by omega
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨Fin.elim0, A, Finset.Subset.rfl, ?_, ?_, ?_⟩
    · intro S₁ S₂ _
      exact Subsingleton.elim S₁ S₂
    · intro x hx T
      have hT : T = ∅ := Subsingleton.elim T ∅
      simpa [hT] using hx
    · simp
  | succ j ih =>
    intro hj1
    obtain ⟨b, X, hXA, hbinj, hXmem, hXsize⟩ := ih (Nat.le_of_succ_le hj1)
    let Bad := ((Finset.univ : Finset (Finset (Fin j))) ×ˢ
        (Finset.univ : Finset (Finset (Fin j)))).image
      (fun p => (∑ i ∈ p.1, b i) - (∑ i ∈ p.2, b i))
    have hBad_card : Bad.card ≤ 4 ^ j := by
      calc Bad.card
          ≤ ((Finset.univ : Finset (Finset (Fin j))) ×ˢ
              (Finset.univ : Finset (Finset (Fin j)))).card := Finset.card_image_le
        _ = (2 ^ j) * (2 ^ j) := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        _ = 4 ^ j := by
            rw [← mul_pow]; norm_num
    have h2j1_le_2d : 2 ^ (j + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hj1
    have h2j1_pos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hN_step : (M + 2 * 4 ^ d + 1) * (2 * S) ^ (2 ^ (j + 1) - 1) ≤ A.card ^ (2 ^ (j + 1)) := by
      have hpow_mul :
          (M + 2 * 4 ^ d + 1) * (2 * S) ^ (2 ^ (j + 1) - 1) * (2 * S) ^ (2 ^ d - 2 ^ (j + 1)) ≤
          A.card ^ (2 ^ (j + 1)) * (2 * S) ^ (2 ^ d - 2 ^ (j + 1)) := by
        have h1 : (2 * S) ^ (2 ^ (j + 1) - 1) * (2 * S) ^ (2 ^ d - 2 ^ (j + 1)) =
            (2 * S) ^ (2 ^ d - 1) := by
          rw [← pow_add]
          congr 1
          omega
        have h2 : A.card ^ (2 ^ d) ≤ A.card ^ (2 ^ (j + 1)) * (2 * S) ^ (2 ^ d - 2 ^ (j + 1)) := by
          calc A.card ^ (2 ^ d)
              = A.card ^ (2 ^ (j + 1) + (2 ^ d - 2 ^ (j + 1))) := by congr 1; omega
            _ = A.card ^ (2 ^ (j + 1)) * A.card ^ (2 ^ d - 2 ^ (j + 1)) := pow_add _ _ _
            _ ≤ A.card ^ (2 ^ (j + 1)) * (2 * S) ^ (2 ^ d - 2 ^ (j + 1)) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_le_2S _)
        calc (M + 2 * 4 ^ d + 1) * (2 * S) ^ (2 ^ (j + 1) - 1) * (2 * S) ^ (2 ^ d - 2 ^ (j + 1))
            = (M + 2 * 4 ^ d + 1) * (2 * S) ^ (2 ^ d - 1) := by rw [mul_assoc, h1]
          _ ≤ A.card ^ (2 ^ d) := hthresh
          _ ≤ A.card ^ (2 ^ (j + 1)) * (2 * S) ^ (2 ^ d - 2 ^ (j + 1)) := h2
      exact Nat.le_of_mul_le_mul_right hpow_mul (pow_pos h2S_pos _)
    have hX2_bound : A.card ^ (2 ^ (j + 1)) ≤ X.card ^ 2 * (2 * S) ^ (2 ^ (j + 1) - 2) := by
      have hsq := Nat.pow_le_pow_left hXsize 2
      rw [mul_pow, ← pow_mul, ← pow_mul] at hsq
      have he1 : 2 ^ j * 2 = 2 ^ (j + 1) := by rw [pow_succ]
      have he2 : (2 ^ j - 1) * 2 = 2 ^ (j + 1) - 2 := by
        rw [pow_succ]
        omega
      rwa [he1, he2] at hsq
    have hX2_ge : (M + 2 * 4 ^ d + 1) * (2 * S) ≤ X.card ^ 2 := by
      have hmul :
          ((M + 2 * 4 ^ d + 1) * (2 * S)) * (2 * S) ^ (2 ^ (j + 1) - 2) ≤
          X.card ^ 2 * (2 * S) ^ (2 ^ (j + 1) - 2) := by
        have hexp : 1 + (2 ^ (j + 1) - 2) = 2 ^ (j + 1) - 1 := by
          have : 2 ≤ 2 ^ (j + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        calc ((M + 2 * 4 ^ d + 1) * (2 * S)) * (2 * S) ^ (2 ^ (j + 1) - 2)
            = (M + 2 * 4 ^ d + 1) * ((2 * S) ^ 1 * (2 * S) ^ (2 ^ (j + 1) - 2)) := by ring
          _ = (M + 2 * 4 ^ d + 1) * (2 * S) ^ (2 ^ (j + 1) - 1) := by rw [← pow_add, hexp]
          _ ≤ A.card ^ (2 ^ (j + 1)) := hN_step
          _ ≤ X.card ^ 2 * (2 * S) ^ (2 ^ (j + 1) - 2) := hX2_bound
      exact Nat.le_of_mul_le_mul_right hmul (pow_pos h2S_pos _)
    have h4j_le : 4 ^ j ≤ 4 ^ d := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_succ_le hj1)
    have h2bad_le : 2 * (2 * Bad.card + 1) * S ≤ X.card ^ 2 := by
      have h1 : 2 * Bad.card + 1 ≤ M + 2 * 4 ^ d + 1 := by omega
      calc 2 * (2 * Bad.card + 1) * S = (2 * Bad.card + 1) * (2 * S) := by ring
        _ ≤ (M + 2 * 4 ^ d + 1) * (2 * S) := Nat.mul_le_mul_right _ h1
        _ ≤ X.card ^ 2 := hX2_ge
    have hbig : (2 * Bad.card + 1) * S < X.card ^ 2 := by
      have hpos : 0 < (2 * Bad.card + 1) * S := Nat.mul_pos (by omega) hS_pos
      linarith
    obtain ⟨bj, hbj_pos, hbj_not_bad, hshift⟩ := exists_good_shift hXA hbig
    let X' := X.filter (fun x => x + bj ∈ X)
    let b' : Fin (j + 1) → ℕ := Fin.snoc b bj
    have hX'_ge : X.card ^ 2 ≤ X'.card * (2 * S) := by
      have h2 := Nat.mul_le_mul_left 2 hshift
      have h2' : 2 * X.card ^ 2 ≤ X'.card * (2 * S) + 2 * (2 * Bad.card + 1) * S := by
        calc 2 * X.card ^ 2
            ≤ 2 * (S * (X'.card + 2 * Bad.card + 1)) := h2
          _ = X'.card * (2 * S) + 2 * (2 * Bad.card + 1) * S := by ring
      omega
    have hX'_size : A.card ^ (2 ^ (j + 1)) ≤ X'.card * (2 * S) ^ (2 ^ (j + 1) - 1) := by
      have hexp : 1 + (2 ^ (j + 1) - 2) = 2 ^ (j + 1) - 1 := by
        have : 2 ≤ 2 ^ (j + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      calc A.card ^ (2 ^ (j + 1))
          ≤ X.card ^ 2 * (2 * S) ^ (2 ^ (j + 1) - 2) := hX2_bound
        _ ≤ (X'.card * (2 * S)) * (2 * S) ^ (2 ^ (j + 1) - 2) := Nat.mul_le_mul_right _ hX'_ge
        _ = X'.card * ((2 * S) ^ 1 * (2 * S) ^ (2 ^ (j + 1) - 2)) := by ring
        _ = X'.card * (2 * S) ^ (2 ^ (j + 1) - 1) := by rw [← pow_add, hexp]
    refine ⟨b', X', Finset.Subset.trans (Finset.filter_subset _ _) hXA,
      subset_sum_snoc_injective hbinj hbj_pos hbj_not_bad, ?_, hX'_size⟩
    intro x hx' T
    rcases Finset.mem_filter.mp hx' with ⟨hxX, hxbX⟩
    let T₀ : Finset (Fin j) := Finset.univ.filter (fun i : Fin j => i.castSucc ∈ T)
    have hsumT : ∑ i ∈ T, b' i = (∑ i ∈ T₀, b i) + (if Fin.last j ∈ T then bj else 0) := by
      have hsplit : ∑ i ∈ T, b' i = ∑ i : Fin (j + 1), if i ∈ T then b' i else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsplit, Fin.sum_univ_castSucc]
      have hleft :
          ∑ i : Fin j, (if i.castSucc ∈ T then b' i.castSucc else 0) =
          ∑ i ∈ T₀, b i := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [b']
      rw [hleft]
      simp [b']
    rw [hsumT]
    by_cases hlast : Fin.last j ∈ T
    · simp only [hlast, ↓reduceIte]
      have heq : x + ((∑ i ∈ T₀, b i) + bj) = (x + bj) + ∑ i ∈ T₀, b i := by omega
      rw [heq]
      exact hXmem (x + bj) hxbX T₀
    · simp only [hlast, ↓reduceIte, add_zero]
      exact hXmem x hxX T₀

private lemma sort_steps {d : ℕ} {b : Fin d → ℕ}
    (hinj : Function.Injective (fun S : Finset (Fin d) => ∑ i ∈ S, b i)) :
    ∃ (b' : Fin d → ℕ) (σ : Fin d ≃ Fin d),
      (∀ i, b' i = b (σ i)) ∧
      (∀ i, 0 < b' i) ∧
      StrictMono b' ∧
      Function.Injective (fun S : Finset (Fin d) => ∑ i ∈ S, b' i) := by
  have hb_inj : Function.Injective b := by
    intro i j hij
    have hsing : ({i} : Finset (Fin d)) = {j} := hinj (by simpa using hij)
    exact Finset.singleton_injective hsing
  have hb_pos : ∀ i, 0 < b i := by
    intro i
    by_contra h0
    have hbi0 : b i = 0 := by omega
    have hsing : ({i} : Finset (Fin d)) = ∅ := hinj (by simpa using hbi0)
    exact Finset.singleton_ne_empty i hsing
  let Img := Finset.univ.image b
  have hImg_card : Img.card = d := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin d ↪o ℕ := Img.orderEmbOfFin hImg_card
  let b' : Fin d → ℕ := fun i => emb i
  have hb'_mem : ∀ i, b' i ∈ Img := fun i => Finset.orderEmbOfFin_mem Img hImg_card i
  have hex : ∀ i : Fin d, ∃ j : Fin d, b j = b' i := fun i => by
    rcases Finset.mem_image.mp (hb'_mem i) with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let f : Fin d → Fin d := fun i => Classical.choose (hex i)
  have hf_eq : ∀ i, b' i = b (f i) := fun i => (Classical.choose_spec (hex i)).symm
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h
    apply emb.injective
    change b' i₁ = b' i₂
    rw [hf_eq i₁, hf_eq i₂, h]
  let σ : Fin d ≃ Fin d := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_eq : ∀ i, b' i = b (σ i) := hf_eq
  have hb'_sum : ∀ S : Finset (Fin d), ∑ i ∈ S, b' i = ∑ j ∈ S.map σ.toEmbedding, b j := by
    intro S
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => hσ_eq i
  have hb'_inj : Function.Injective (fun S : Finset (Fin d) => ∑ i ∈ S, b' i) := by
    intro S₁ S₂ hS
    dsimp only at hS
    rw [hb'_sum S₁, hb'_sum S₂] at hS
    have hmap := hinj hS
    ext i
    have := Finset.ext_iff.mp hmap (σ i)
    simpa using this
  exact ⟨b', σ, hσ_eq, fun i => hσ_eq i ▸ hb_pos (σ i), emb.strictMono, hb'_inj⟩

theorem solymosi_cube_extraction : OMA.R_Green60_green_60_R1.H1 := by
  intro d M A hA1 hthresh
  obtain ⟨b, X, _, hbinj, hXmem, hXsize⟩ := iterative_extraction hA1 hthresh d le_rfl
  have h2S_pos : 0 < 2 * (A + A).card := by
    have := card_le_card_add_self hA1
    omega
  have hM_le : M ≤ X.card := by
    have hmul : (M + 2 * 4 ^ d + 1) * (2 * (A + A).card) ^ (2 ^ d - 1) ≤
        X.card * (2 * (A + A).card) ^ (2 ^ d - 1) := le_trans hthresh hXsize
    have hle := Nat.le_of_mul_le_mul_right hmul (pow_pos h2S_pos _)
    omega
  obtain ⟨b', σ, hσ_eq, hb'pos, hb'mono, hb'inj⟩ := sort_steps hbinj
  refine ⟨b', X, hb'pos, hb'mono, hb'inj, hM_le, ?_⟩
  intro x hx S
  have hsum : ∑ i ∈ S, b' i = ∑ j ∈ S.map σ.toEmbedding, b j := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => hσ_eq i
  rw [hsum]
  exact hXmem x hx (S.map σ.toEmbedding)

end OMA.Green60R1H1

theorem OMA.solution : OMA.R_Green60_green_60_R1.H1 := OMA.Green60R1H1.solymosi_cube_extraction
