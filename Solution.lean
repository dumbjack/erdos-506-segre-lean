module

public import Mathlib

@[expose] public section

namespace Erdos506

open EuclideanGeometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

noncomputable def numCircles (P : Set ℝ²) : ℕ :=
  Set.ncard { s : Sphere ℝ² | 3 ≤ {p ∈ P | p ∈ s}.ncard }

section Helpers

private noncomputable def mkPt (x y : ℝ) : ℝ² :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma mkPt_apply_zero (x y : ℝ) : mkPt x y 0 = x := by
  simp [mkPt]

private lemma mkPt_apply_one (x y : ℝ) : mkPt x y 1 = y := by
  simp [mkPt]

private lemma dist_sq_eq (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq]

private lemma ext_R2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma sphere_eq_of_three_mem {a b c : ℝ²} {s₁ s₂ : Sphere ℝ²}
    (ha₁ : a ∈ s₁) (hb₁ : b ∈ s₁) (hc₁ : c ∈ s₁)
    (ha₂ : a ∈ s₂) (hb₂ : b ∈ s₂) (hc₂ : c ∈ s₂)
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    s₁ = s₂ := by
  have h1a : dist a s₁.center ^ 2 = s₁.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp ha₁]
  have h1b : dist b s₁.center ^ 2 = s₁.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp hb₁]
  have h1c : dist c s₁.center ^ 2 = s₁.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp hc₁]
  have h2a : dist a s₂.center ^ 2 = s₂.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp ha₂]
  have h2b : dist b s₂.center ^ 2 = s₂.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp hb₂]
  have h2c : dist c s₂.center ^ 2 = s₂.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp hc₂]
  rw [dist_sq_eq] at h1a h1b h1c h2a h2b h2c
  have eq1 : (b 0 - a 0) * (s₁.center 0 - s₂.center 0) +
      (b 1 - a 1) * (s₁.center 1 - s₂.center 1) = 0 := by linarith
  have eq2 : (c 0 - a 0) * (s₁.center 0 - s₂.center 0) +
      (c 1 - a 1) * (s₁.center 1 - s₂.center 1) = 0 := by linarith
  have hdx : ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) *
      (s₁.center 0 - s₂.center 0) = 0 := by
    linear_combination (c 1 - a 1) * eq1 - (b 1 - a 1) * eq2
  have hdy : ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) *
      (s₁.center 1 - s₂.center 1) = 0 := by
    linear_combination -(c 0 - a 0) * eq1 + (b 0 - a 0) * eq2
  have hx : s₁.center 0 = s₂.center 0 := by
    rcases mul_eq_zero.mp hdx with h | h
    · exact absurd h hdet
    · linarith
  have hy : s₁.center 1 = s₂.center 1 := by
    rcases mul_eq_zero.mp hdy with h | h
    · exact absurd h hdet
    · linarith
  have hcenter : s₁.center = s₂.center := ext_R2 hx hy
  have hrad : s₁.radius = s₂.radius := by
    have r1 := EuclideanGeometry.mem_sphere.mp ha₁
    have r2 := EuclideanGeometry.mem_sphere.mp ha₂
    rw [← r1, ← r2, hcenter]
  cases s₁; cases s₂
  simp only at hcenter hrad
  subst hcenter; subst hrad; rfl

private lemma det_ne_zero_of_mem_sphere {a b c : ℝ²} {s : Sphere ℝ²}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0 := by
  intro hdet
  have h1a : dist a s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp ha]
  have h1b : dist b s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp hb]
  have h1c : dist c s.center ^ 2 = s.radius ^ 2 := by rw [EuclideanGeometry.mem_sphere.mp hc]
  rw [dist_sq_eq] at h1a h1b h1c
  have hab_sq : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := by
    intro h0
    apply hab
    exact ext_R2 (by nlinarith) (by nlinarith)
  set t : ℝ := ((c 0 - a 0) * (b 0 - a 0) + (c 1 - a 1) * (b 1 - a 1)) /
      ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)
  have hc0 : c 0 - a 0 = t * (b 0 - a 0) := by
    dsimp only [t]
    field_simp [hab_sq]
    linear_combination -(b 1 - a 1) * hdet
  have hc1 : c 1 - a 1 = t * (b 1 - a 1) := by
    dsimp only [t]
    field_simp [hab_sq]
    linear_combination (b 0 - a 0) * hdet
  have ht0 : t ≠ 0 := by
    intro ht
    apply hac
    simp only [ht, zero_mul] at hc0 hc1
    exact ext_R2 (by linarith) (by linarith)
  have ht1 : t ≠ 1 := by
    intro ht
    apply hbc
    simp only [ht, one_mul] at hc0 hc1
    exact ext_R2 (by linarith) (by linarith)
  have hquad : t * (t - 1) * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) = 0 := by
    have e1 : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 +
        2 * ((a 0 - s.center 0) * (b 0 - a 0) + (a 1 - s.center 1) * (b 1 - a 1)) = 0 := by
      linarith
    have e2 : (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 +
        2 * ((a 0 - s.center 0) * (c 0 - a 0) + (a 1 - s.center 1) * (c 1 - a 1)) = 0 := by
      linarith
    rw [hc0, hc1] at e2
    linear_combination e2 - t * e1
  rcases mul_eq_zero.mp hquad with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact ht0 h
    · exact ht1 (sub_eq_zero.mp h)
  · exact hab_sq h

private noncomputable def p0 : ℝ² := mkPt 0 0

private noncomputable def circlePt : Fin 7 → ℝ²
  | 0 => mkPt 1 0
  | 1 => mkPt (-1) 0
  | 2 => mkPt 0 1
  | 3 => mkPt 0 (-1)
  | 4 => mkPt (3 / 5) (4 / 5)
  | 5 => mkPt (-3 / 5) (-4 / 5)
  | 6 => mkPt (3 / 5) (-4 / 5)

private noncomputable def unitCircle : Sphere ℝ² := ⟨p0, 1⟩

private lemma circlePt_mem_unitCircle (i : Fin 7) : circlePt i ∈ unitCircle := by
  rw [EuclideanGeometry.mem_sphere]
  have hsq : dist (circlePt i) unitCircle.center ^ 2 = 1 := by
    rw [dist_sq_eq]
    fin_cases i <;> simp [circlePt, unitCircle, p0, mkPt_apply_zero, mkPt_apply_one] <;> norm_num
  have hnn : 0 ≤ dist (circlePt i) unitCircle.center := dist_nonneg
  change dist (circlePt i) unitCircle.center = 1
  nlinarith

private lemma circlePt_ne_p0 (i : Fin 7) : circlePt i ≠ p0 := by
  intro h
  have h1 := circlePt_mem_unitCircle i
  rw [h, EuclideanGeometry.mem_sphere] at h1
  simp [unitCircle] at h1

private lemma circlePt_injective : Function.Injective circlePt := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    have h0 : (circlePt _ 0) = (circlePt _ 0) := congrArg (fun p : ℝ² => p 0) h
    have h1 : (circlePt _ 1) = (circlePt _ 1) := congrArg (fun p : ℝ² => p 1) h
    simp only [circlePt, mkPt_apply_zero, mkPt_apply_one] at h0 h1
    linarith

private noncomputable def segreSet : Finset ℝ² :=
  insert p0 (Finset.univ.image circlePt)

private lemma segreSet_card : segreSet.card = 8 := by
  rw [segreSet, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective _ circlePt_injective, Finset.card_fin]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact circlePt_ne_p0

private lemma segreSet_not_collinear : ¬ Collinear ℝ (segreSet : Set ℝ²) := by
  intro hcol
  have hp0 : p0 ∈ (segreSet : Set ℝ²) := by simp [segreSet]
  have hp1 : circlePt 0 ∈ (segreSet : Set ℝ²) := by simp [segreSet]
  have hp2 : circlePt 2 ∈ (segreSet : Set ℝ²) := by simp [segreSet]
  have hsub : ({p0, circlePt 0, circlePt 2} : Set ℝ²) ⊆ (segreSet : Set ℝ²) := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcol3 : Collinear ℝ ({p0, circlePt 0, circlePt 2} : Set ℝ²) := hcol.subset hsub
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol3
  obtain ⟨q, v, hv⟩ := hcol3
  obtain ⟨r0, hr0⟩ := hv p0 (by simp)
  obtain ⟨r1, hr1⟩ := hv (circlePt 0) (by simp)
  obtain ⟨r2, hr2⟩ := hv (circlePt 2) (by simp)
  have e00 := congrArg (fun p : ℝ² => p 0) hr0
  have e01 := congrArg (fun p : ℝ² => p 1) hr0
  have e10 := congrArg (fun p : ℝ² => p 0) hr1
  have e11 := congrArg (fun p : ℝ² => p 1) hr1
  have e20 := congrArg (fun p : ℝ² => p 0) hr2
  have e21 := congrArg (fun p : ℝ² => p 1) hr2
  simp [p0, circlePt, mkPt_apply_zero, mkPt_apply_one] at e00 e01 e10 e11 e20 e21
  have hdet : (r1 - r0) * (r2 - r0) * (v 0 * v 1 - v 1 * v 0) = 0 := by ring
  nlinarith

private lemma segreSet_not_cospherical : ¬ Cospherical (segreSet : Set ℝ²) := by
  rintro ⟨c, r, hr⟩
  let s : Sphere ℝ² := ⟨c, r⟩
  have hm0 : p0 ∈ s := hr p0 (by simp [segreSet])
  have hm1 : circlePt 0 ∈ s := hr (circlePt 0) (by simp [segreSet])
  have hm2 : circlePt 1 ∈ s := hr (circlePt 1) (by simp [segreSet])
  have hdet := det_ne_zero_of_mem_sphere hm0 hm1 hm2
    (circlePt_ne_p0 0).symm (circlePt_ne_p0 1).symm
    (fun h => by have := circlePt_injective h; omega)
  simp [p0, circlePt, mkPt_apply_zero, mkPt_apply_one] at hdet

private def goodPairs : Finset (Finset (Fin 7)) :=
  (Finset.univ.powersetCard 2).filter fun u =>
    u ≠ {0, 1} ∧ u ≠ {2, 3} ∧ u ≠ {4, 5}

private lemma goodPairs_card : goodPairs.card = 18 := by
  decide

private lemma antipodal_det_zero (i j : Fin 7)
    (hij : ({i, j} : Finset (Fin 7)) = {0, 1} ∨
           ({i, j} : Finset (Fin 7)) = {2, 3} ∨
           ({i, j} : Finset (Fin 7)) = {4, 5}) :
    (circlePt i 0 - p0 0) * (circlePt j 1 - p0 1) -
      (circlePt i 1 - p0 1) * (circlePt j 0 - p0 0) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [p0, circlePt, mkPt_apply_zero, mkPt_apply_one] at hij ⊢ <;>
    try norm_num
  all_goals
    exfalso
    revert hij
    decide

private lemma ncard_le_one_of_subsingleton {α : Type*} {s : Set α} (hs : s.Subsingleton) :
    s.ncard ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hseq : s = {x} := Set.Subset.antisymm (fun y hy => hs hy hx) (Set.singleton_subset_iff.mpr hx)
    rw [hseq, Set.ncard_singleton]

private lemma ncard_biUnion_subsingleton_le {α β : Type*} [DecidableEq α]
    (U : Finset α) (f : α → Set β) (hf : ∀ u ∈ U, (f u).Subsingleton) :
    (⋃ u ∈ U, f u).ncard ≤ U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert u U hu ih =>
    have hset : (⋃ v ∈ insert u U, f v) = f u ∪ ⋃ v ∈ U, f v := by
      ext x; simp
    rw [hset, Finset.card_insert_of_notMem hu]
    have h1 : (f u).ncard ≤ 1 := ncard_le_one_of_subsingleton (hf u (Finset.mem_insert_self u U))
    have h2 : (⋃ v ∈ U, f v).ncard ≤ U.card :=
      ih (fun v hv => hf v (Finset.mem_insert_of_mem hv))
    have h3 := Set.ncard_union_le (f u) (⋃ v ∈ U, f v)
    omega

private lemma segreSet_numCircles_lt : numCircles (segreSet : Set ℝ²) < (8 - 1).choose 2 := by
  have hchoose : (8 - 1).choose 2 = 21 := by decide
  rw [hchoose]
  let S : Set (Sphere ℝ²) := { s : Sphere ℝ² | 3 ≤ {p ∈ (segreSet : Set ℝ²) | p ∈ s}.ncard }
  change S.ncard < 21
  let fiber (u : Finset (Fin 7)) : Set (Sphere ℝ²) :=
    { s : Sphere ℝ² | p0 ∈ s ∧ ∀ i ∈ u, circlePt i ∈ s }
  have hfiber_subsingleton : ∀ u ∈ goodPairs, (fiber u).Subsingleton := by
    intro u hu s₁ hs₁ s₂ hs₂
    have hcard : u.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1).2
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
    have h1i : circlePt i ∈ s₁ := hs₁.2 i (by simp)
    have h1j : circlePt j ∈ s₁ := hs₁.2 j (by simp)
    have h2i : circlePt i ∈ s₂ := hs₂.2 i (by simp)
    have h2j : circlePt j ∈ s₂ := hs₂.2 j (by simp)
    have hdet := det_ne_zero_of_mem_sphere hs₁.1 h1i h1j
      (circlePt_ne_p0 i).symm (circlePt_ne_p0 j).symm (fun h => hij (circlePt_injective h))
    exact sphere_eq_of_three_mem hs₁.1 h1i h1j hs₂.1 h2i h2j hdet
  have hS_sub : S ⊆ insert unitCircle (⋃ u ∈ goodPairs, fiber u) := by
    intro s hs
    have h3s : 3 ≤ {p ∈ (segreSet : Set ℝ²) | p ∈ s}.ncard := hs
    have hfin : {p ∈ (segreSet : Set ℝ²) | p ∈ s}.Finite :=
      (segreSet.finite_toSet).subset (fun _ hp => hp.1)
    by_cases hp0 : p0 ∈ s
    · right
      have hcard_diff : 2 ≤ ({p ∈ (segreSet : Set ℝ²) | p ∈ s} \ {p0}).ncard := by
        have hmem : p0 ∈ {p ∈ (segreSet : Set ℝ²) | p ∈ s} := ⟨by simp [segreSet], hp0⟩
        have h1 := Set.ncard_sdiff_singleton_add_one hmem hfin
        omega
      have hsub_img : {p ∈ (segreSet : Set ℝ²) | p ∈ s} \ {p0} ⊆
          (Finset.univ.image circlePt : Set ℝ²) := by
        intro p ⟨⟨hpP, _⟩, hpne⟩
        simp only [segreSet, Finset.coe_insert, Set.mem_insert_iff] at hpP
        rcases hpP with rfl | hpP
        · exact absurd rfl hpne
        · exact hpP
      have hlt : 1 < ({p ∈ (segreSet : Set ℝ²) | p ∈ s} \ {p0}).ncard := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (hfin.subset Set.sdiff_subset)).mp hlt
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hsub_img ha)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hsub_img hb)
      have hij : i ≠ j := fun h => hab (congrArg circlePt h)
      have hu_good : ({i, j} : Finset (Fin 7)) ∈ goodPairs := by
        simp only [goodPairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and, Finset.card_pair hij]
        refine ⟨?_, ?_, ?_⟩
        · intro heq
          exact det_ne_zero_of_mem_sphere hp0 ha.1.2 hb.1.2
            (circlePt_ne_p0 i).symm (circlePt_ne_p0 j).symm hab
            (antipodal_det_zero i j (Or.inl heq))
        · intro heq
          exact det_ne_zero_of_mem_sphere hp0 ha.1.2 hb.1.2
            (circlePt_ne_p0 i).symm (circlePt_ne_p0 j).symm hab
            (antipodal_det_zero i j (Or.inr (Or.inl heq)))
        · intro heq
          exact det_ne_zero_of_mem_sphere hp0 ha.1.2 hb.1.2
            (circlePt_ne_p0 i).symm (circlePt_ne_p0 j).symm hab
            (antipodal_det_zero i j (Or.inr (Or.inr heq)))
      refine Set.mem_iUnion₂.mpr ⟨{i, j}, hu_good, hp0, ?_⟩
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact ha.1.2
      · exact hb.1.2
    · left
      have hsub_circ : ∀ p ∈ {p ∈ (segreSet : Set ℝ²) | p ∈ s}, p ∈ unitCircle := by
        intro p ⟨hpP, hps⟩
        simp only [segreSet, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          Finset.mem_image, Finset.mem_univ, true_and] at hpP
        rcases hpP with rfl | ⟨i, rfl⟩
        · exact absurd hps hp0
        · exact circlePt_mem_unitCircle i
      have h3 : 3 ≤ hfin.toFinset.card := by
        rwa [← Set.ncard_eq_toFinset_card _ hfin]
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h3
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht_card
      have ha : a ∈ {p ∈ (segreSet : Set ℝ²) | p ∈ s} := hfin.mem_toFinset.mp (ht_sub (by simp))
      have hb : b ∈ {p ∈ (segreSet : Set ℝ²) | p ∈ s} := hfin.mem_toFinset.mp (ht_sub (by simp))
      have hc : c ∈ {p ∈ (segreSet : Set ℝ²) | p ∈ s} := hfin.mem_toFinset.mp (ht_sub (by simp))
      have hdet := det_ne_zero_of_mem_sphere ha.2 hb.2 hc.2 hab hac hbc
      exact sphere_eq_of_three_mem ha.2 hb.2 hc.2
        (hsub_circ a ha) (hsub_circ b hb) (hsub_circ c hc) hdet
  have hunion_fin : (⋃ u ∈ goodPairs, fiber u).Finite :=
    goodPairs.finite_toSet.biUnion fun u hu => (hfiber_subsingleton u hu).finite
  have hbound : (⋃ u ∈ goodPairs, fiber u).ncard ≤ goodPairs.card :=
    ncard_biUnion_subsingleton_le goodPairs fiber hfiber_subsingleton
  have hS_le : S.ncard ≤ 1 + goodPairs.card := by
    calc S.ncard
        ≤ (insert unitCircle (⋃ u ∈ goodPairs, fiber u)).ncard :=
          Set.ncard_le_ncard hS_sub (hunion_fin.insert unitCircle)
      _ ≤ (⋃ u ∈ goodPairs, fiber u).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ goodPairs.card + 1 := by omega
      _ = 1 + goodPairs.card := by omega
  rw [goodPairs_card] at hS_le
  omega

end Helpers

theorem erdos_506.variants.segre_n_eq_eight :
    ∃ P : Finset ℝ²,
      P.card = 8 ∧ ¬ Collinear ℝ (P : Set ℝ²) ∧ ¬ Cospherical (P : Set ℝ²) ∧
      numCircles (P : Set ℝ²) < (8 - 1).choose 2 :=
  ⟨segreSet, segreSet_card, segreSet_not_collinear, segreSet_not_cospherical,
    segreSet_numCircles_lt⟩

end Erdos506
