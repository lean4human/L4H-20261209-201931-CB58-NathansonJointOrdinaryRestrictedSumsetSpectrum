import Target

open Matrix Finset NathansonP18b
open scoped Pointwise

-- A change of row is legal when the new row detects the free direction.
theorem NS.replace {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (hu : IsUnit A) (i : ι) (v u : ι → ℚ)
    (hv : ∀ j, j ≠ i → A j ⬝ᵥ v = 0) (hi : A i ⬝ᵥ v ≠ 0)
    (he : u ⬝ᵥ v ≠ 0) : IsUnit (A.updateRow i u) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  let z := x - y
  have hz : (A.updateRow i u) *ᵥ z = 0 := by rw [show z = x-y from rfl, mulVec_sub, h, sub_self]
  let c := (A i ⬝ᵥ z) / (A i ⬝ᵥ v)
  have hcv : z = c • v := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    funext j
    change A j ⬝ᵥ z = A j ⬝ᵥ (c • v)
    rw [dotProduct_smul, smul_eq_mul]
    by_cases hj : j = i
    · subst j
      exact (div_mul_cancel₀ _ hi).symm
    · rw [hv j hj, mul_zero]
      have e := congrFun hz j
      change A.updateRow i u j ⬝ᵥ z = 0 at e
      rw [show A.updateRow i u j = A j by ext k; simp [Matrix.updateRow_apply, hj]] at e
      exact e
  have e := congrFun hz i
  change A.updateRow i u i ⬝ᵥ z = 0 at e
  have ex : u ⬝ᵥ z = 0 := by
    rw [show A.updateRow i u i = u by ext k; simp [Matrix.updateRow_apply]] at e
    exact e
  rw [hcv, dotProduct_smul, smul_eq_mul] at ex
  have hc := (mul_eq_zero.mp ex).resolve_right he
  rw [hc, zero_smul] at hcv
  exact sub_eq_zero.mp hcv

-- Follow a ray until one of the finitely many inequalities becomes tight.
theorem NS.hit {ι ρ : Type} [Fintype ι] [Fintype ρ]
    (R : ρ → ι → ℚ) (b : ρ → ℚ) (x v : ι → ℚ)
    (hx : ∀ r, b r ≤ R r ⬝ᵥ x) (hv : ∃ r, R r ⬝ᵥ v < 0) :
    ∃ (r : ρ) (y : ι → ℚ), R r ⬝ᵥ v ≠ 0 ∧ (∀ j, b j ≤ R j ⬝ᵥ y) ∧
      R r ⬝ᵥ y = b r ∧ (∀ j, R j ⬝ᵥ v = 0 → R j ⬝ᵥ y = R j ⬝ᵥ x) := by
  classical
  let S := univ.filter fun r => R r ⬝ᵥ v < 0
  let f := fun r => (R r ⬝ᵥ x - b r) / (-(R r ⬝ᵥ v))
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := hv
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨r,hr,hm⟩ := S.exists_min_image f hs
  have hd := (mem_filter.mp hr).2
  have hf : 0 ≤ f r := div_nonneg (sub_nonneg.mpr (hx r)) (by linarith)
  refine ⟨r,x + f r • v,hd.ne,?_,?_,?_⟩
  · intro j
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases e : R j ⬝ᵥ v < 0
    · have ht := (le_div_iff₀ (neg_pos.mpr e)).mp (hm j (mem_filter.mpr ⟨mem_univ _, e⟩))
      linarith
    · exact (hx j).trans (le_add_of_nonneg_right (mul_nonneg hf (le_of_not_gt e)))
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have ht : f r * (-(R r ⬝ᵥ v)) = R r ⬝ᵥ x - b r :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr hd.ne)
    linarith
  · intro j hj
    rw [dotProduct_add, dotProduct_smul, hj, smul_zero, add_zero]

noncomputable def NS.rows {ι ρ : Type} (R : ρ → ι → ℚ) (m : ι → ρ) :
    Matrix ι ι ℚ := Matrix.of fun i => R (m i)

theorem NS.vertex {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    (R : ρ → ι → ℚ) (b : ρ → ℚ)
    (start : ∃ x, ∀ r, b r ≤ R r ⬝ᵥ x)
    (base : ∃ m, IsUnit (NS.rows R m)) (S : Finset ι) :
    ∃ (x : ι → ℚ) (m : ι → ρ), (∀ r, b r ≤ R r ⬝ᵥ x) ∧
      IsUnit (NS.rows R m) ∧ ∀ i ∈ S, R (m i) ⬝ᵥ x = b (m i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := start
    obtain ⟨m,hm⟩ := base
    exact ⟨x,m,hx,hm,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x,m,hx,hm,hs⟩ := ih
    obtain ⟨v,hv⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hm) (Pi.single i 1)
    have e (j : ι) : R (m j) ⬝ᵥ v = if j = i then 1 else 0 := by
      change (NS.rows R m *ᵥ v) j = _
      rw [hv, Pi.single_apply]
    have hdir : ∃ w : ι → ℚ, (∀ j, j ≠ i → R (m j) ⬝ᵥ w = 0) ∧
        R (m i) ⬝ᵥ w ≠ 0 ∧ ∃ r, R r ⬝ᵥ w < 0 := by
      by_cases hw : ∃ r, R r ⬝ᵥ v < 0
      · exact ⟨v, fun j hj => by simp [e,hj], by simp [e], hw⟩
      · exact ⟨-v, fun j hj => by simp [dotProduct_neg, e, hj],
          by simp [dotProduct_neg, e], m i, by simp [dotProduct_neg, e]⟩
    obtain ⟨w,hz,hn,hw⟩ := hdir
    obtain ⟨r,y,hr,hy,ht,hk⟩ := NS.hit R b x w hx hw
    refine ⟨y,Function.update m i r,hy,?_,?_⟩
    · have hh : NS.rows R (Function.update m i r) = (NS.rows R m).updateRow i (R r) := by
        ext j k
        by_cases h : j = i <;> simp [NS.rows, Matrix.updateRow_apply, h]
      rw [hh]
      exact NS.replace _ hm i w (R r) hz hn hr
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j; simpa using ht
      · have hji : j ≠ i := by rintro rfl; exact hi h
        rw [Function.update_of_ne hji, hk _ (hz j hji), hs j h]

theorem NS.bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (h : ℕ)
    (ha : ∀ i j, |A i j| ≤ (h : ℤ)) :
    |A.det| ≤ (Nat.factorial (Fintype.card ι) : ℤ) * (h : ℤ)^Fintype.card ι := by
  rw [Matrix.det_apply']
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, (h : ℤ)^Fintype.card ι := by
      apply Finset.sum_le_sum
      intro σ _
      have us : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
      simp only [Int.cast_id, abs_mul, us, one_mul, Finset.abs_prod]
      simpa using Finset.prod_le_prod₀ (s := (univ : Finset ι))
        (fun i _ => abs_nonneg (A (σ i) i)) (fun i _ => ha (σ i) i)
    _ = _ := by simp [Fintype.card_perm]

noncomputable def NS.cast {ι : Type} (u : ι → ℤ) : ι → ℚ := fun i => u i

theorem NS.cast_dot {ι : Type} [Fintype ι] (u v : ι → ℤ) :
    NS.cast u ⬝ᵥ NS.cast v = ((u ⬝ᵥ v : ℤ) : ℚ) := by
  simp [dotProduct, NS.cast]

theorem NS.scale {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (b : ι → ℤ) (x : ι → ℚ) (h : ℕ)
    (ha : ∀ i j, |A i j| ≤ (h : ℤ)) (hb : ∀ i, |b i| ≤ (h : ℤ))
    (hu : IsUnit (A.map (Int.castRingHom ℚ)))
    (hx : A.map (Int.castRingHom ℚ) *ᵥ x = NS.cast b) :
    ∃ (z : ι → ℤ) (c : ℚ), 0 < c ∧ NS.cast z = c • x ∧
      ∀ i, |z i| ≤ (Nat.factorial (Fintype.card ι) : ℤ) * (h : ℤ)^Fintype.card ι := by
  let B := A.map (Int.castRingHom ℚ)
  have hn : B.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have u (i : ι) : ((A.cramer b i : ℤ) : ℚ) = B.det * x i := by
    have e : NS.cast (A.cramer b) = B.cramer (NS.cast b) := by
      funext j
      rw [NS.cast, Matrix.cramer_apply, Matrix.cramer_apply]
      change (Int.castRingHom ℚ) (A.updateCol j b).det = _
      rw [RingHom.map_det]
      congr 1
      ext k l
      by_cases e : l = j <;> simp [B, NS.cast, e]
    have hv := congrFun e i
    change ((A.cramer b i : ℤ) : ℚ) = _ at hv
    rw [← hx, Matrix.cramer_eq_adjugate_mulVec B, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply] at hv
    exact hv
  have bd (i : ι) : |A.cramer b i| ≤
      (Nat.factorial (Fintype.card ι) : ℤ) * (h : ℤ)^Fintype.card ι := by
    rw [Matrix.cramer_apply]
    apply NS.bound
    intro j k
    rw [Matrix.updateCol_apply]
    split
    · exact hb j
    · exact ha j k
  rcases lt_or_gt_of_ne hn with hn|hn
  · refine ⟨-(A.cramer b),-B.det,neg_pos.mpr hn,?_,by simpa using bd⟩
    funext i
    simp [NS.cast, u]
  · exact ⟨A.cramer b,B.det,hn,funext u,bd⟩

-- Every short integral comparison is preserved by a small positive vector.
theorem NS.compress {ι : Type} [Fintype ι] [DecidableEq ι] (h : ℕ) (hh : 0 < h)
    (a : ι → ℤ) (ha : ∀ i, 0 < a i) :
    ∃ z : ι → ℤ, (∀ i, 0 < z i ∧ z i ≤ (Nat.factorial (Fintype.card ι) : ℤ) *
      (h : ℤ)^Fintype.card ι) ∧
      ∀ u : ι → ℤ, (∀ i, |u i| ≤ (h : ℤ)) → (u ⬝ᵥ a = 0 ↔ u ⬝ᵥ z = 0) := by
  classical
  let U := (Fintype.piFinset (fun _ : ι => Finset.Icc (-(h : ℤ)) (h : ℤ))).filter
    fun u => 0 ≤ u ⬝ᵥ a
  have mem (u : ι → ℤ) : u ∈ U ↔ (∀ i, |u i| ≤ (h : ℤ)) ∧ 0 ≤ u ⬝ᵥ a := by
    simp [U, Fintype.mem_piFinset, abs_le]
  let R := fun r : ↥U => NS.cast r.val
  let b := fun r : ↥U => if 0 < r.val ⬝ᵥ a then (1 : ℤ) else 0
  have feasibleStart : ∀ r : ↥U, (b r : ℚ) ≤ R r ⬝ᵥ NS.cast a := by
    intro r
    unfold R
    rw [NS.cast_dot]
    have hr := ((mem _).mp r.property).2
    have e : b r ≤ r.val ⬝ᵥ a := by unfold b; split <;> omega
    exact_mod_cast e
  have unit (i : ι) : (Pi.single i (1 : ℤ)) ∈ U := by
    apply (mem _).mpr
    constructor
    · intro j
      by_cases hji : j = i <;> simp [hji]; omega
    · simpa using (ha i).le
  let e := fun i => (⟨Pi.single i (1 : ℤ), unit i⟩ : ↥U)
  have base : NS.rows R e = 1 := by
    ext i j
    by_cases he : i = j <;> simp [NS.rows, R, NS.cast, e,
      Matrix.one_apply, he, Ne.symm]
  obtain ⟨x,m,hx,hm,ht⟩ := NS.vertex R (NS.cast b) ⟨NS.cast a, feasibleStart⟩
    ⟨e,by rw [base]; exact isUnit_one⟩ univ
  let A := Matrix.of fun i => (m i).val
  have hA : ∀ i j, |A i j| ≤ (h : ℤ) := fun i => ((mem _).mp (m i).property).1
  have hb : ∀ i, |b (m i)| ≤ (h : ℤ) := by
    intro i
    unfold b
    split <;> simp; omega
  have hc : A.map (Int.castRingHom ℚ) = NS.rows R m := rfl
  obtain ⟨z,c,hc',hz,bd⟩ := NS.scale A (fun i => b (m i)) x h hA hb
    (hc.symm ▸ hm) (by rw [hc]; exact funext fun i => ht i (mem_univ _))
  have pos (u : ι → ℤ) (hu : ∀ i, |u i| ≤ (h : ℤ)) (hp : 0 ≤ u ⬝ᵥ a) :
      0 ≤ u ⬝ᵥ z ∧ (0 < u ⬝ᵥ a → 0 < u ⬝ᵥ z) := by
    let r : ↥U := ⟨u,(mem _).mpr ⟨hu,hp⟩⟩
    have g := hx r
    change (b r : ℚ) ≤ NS.cast u ⬝ᵥ x at g
    simp only [b, r, apply_ite, Int.cast_one, Int.cast_zero] at g
    have f : ((u ⬝ᵥ z : ℤ) : ℚ) = c * (NS.cast u ⬝ᵥ x) := by
      rw [← NS.cast_dot, hz, dotProduct_smul, smul_eq_mul]
    by_cases hp' : 0 < u ⬝ᵥ a
    · simp [hp'] at g
      have v : 0 < ((u ⬝ᵥ z : ℤ) : ℚ) := by rw [f]; exact mul_pos hc' (by linarith)
      have w : 0 < u ⬝ᵥ z := by exact_mod_cast v
      exact ⟨w.le,fun _ => w⟩
    · simp [hp'] at g
      have v : 0 ≤ ((u ⬝ᵥ z : ℤ) : ℚ) := by rw [f]; exact mul_nonneg hc'.le g
      exact ⟨by exact_mod_cast v, fun h => (hp' h).elim⟩
  refine ⟨z,?_,?_⟩
  · intro i
    have l := (mem _).mp (unit i)
    have w := (pos _ l.1 l.2).2 (by simpa using ha i)
    exact ⟨by simpa using w,(le_abs_self _).trans (bd i)⟩
  · intro u hu
    have hn : ∀ i, |(-u) i| ≤ (h : ℤ) := by simpa using hu
    constructor
    · intro e0
      have v := (pos _ hu e0.ge).1
      have w := (pos _ hn (by rw [neg_dotProduct,e0,neg_zero])).1
      rw [neg_dotProduct] at w
      omega
    · intro e0
      rcases lt_trichotomy (u ⬝ᵥ a) 0 with lt|eq|gt
      · have l : 0 < (-u) ⬝ᵥ a := by rw [neg_dotProduct]; exact neg_pos.mpr lt
        have v := (pos _ hn l.le).2 l
        rw [neg_dotProduct,e0] at v
        omega
      · exact eq
      · exact ((pos _ hu gt.le).2 gt).ne' e0 |>.elim

theorem NS.image_card {α : Type} (T : Finset α) (f g : α → ℤ)
    (h : ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ g x = g y) :
    (T.image f).card = (T.image g).card := by
  classical
  let D := T.image (fun x => (f x,g x))
  have l : Set.InjOn Prod.fst (D : Set (ℤ × ℤ)) := by
    intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact Prod.ext he ((h a ha b hb).mp he)
  have r : Set.InjOn Prod.snd (D : Set (ℤ × ℤ)) := by
    intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact Prod.ext ((h a ha b hb).mpr he) he
  simpa [D, Finset.image_image, Function.comp_def] using
    (Finset.card_image_of_injOn l).trans (Finset.card_image_of_injOn r).symm

-- A fixed set of labels parametrizes both families of sums.
noncomputable def NS.sums {α : Type} (T : Finset α) (f : α → ℤ) (h : ℕ) :=
  (Fintype.piFinset (fun _ : Fin h => T)).image (fun t => ∑ i, f (t i))

theorem NS.ordinary {α : Type} (T : Finset α) (f : α → ℤ) (h : ℕ) :
    sumset (T.image f) h = NS.sums T f h := by
  classical
  induction h with
  | zero =>
    ext z
    simp [sumset, NS.sums]
  | succ h ih =>
    rw [sumset, ih]
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨Fin.cons a t, Fintype.mem_piFinset.mpr ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using ha
        | succ j => simpa using Fintype.mem_piFinset.mp ht j
      · simp [Fin.sum_univ_succ, add_comm]
    · intro hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      have hm := Fintype.mem_piFinset.mp ht
      refine Finset.mem_add.mpr ⟨_,mem_image.mpr ⟨fun i : Fin h => t i.succ,
        Fintype.mem_piFinset.mpr (fun i => hm i.succ),rfl⟩,_,mem_image_of_mem f (hm 0),?_⟩
      rw [Fin.sum_univ_succ, add_comm]

theorem NS.restricted {α : Type} (T : Finset α) (f : α ↪ ℤ) (h : ℕ) :
    restrictedSumset (T.image f) h =
      (T.powersetCard h).image (fun s => ∑ i ∈ s, f i) := by
  classical
  rw [restrictedSumset, ← Finset.map_eq_image, Finset.powersetCard_map,
    Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro s _
  change ∑ j ∈ s.map f, id j = _
  rw [Finset.sum_map]
  rfl

theorem NS.agree {ι α β : Type} [Fintype ι] (h : ℕ) (a z : ι → ℤ)
    (keep : ∀ u : ι → ℤ, (∀ i, |u i| ≤ (h : ℤ)) → (u ⬝ᵥ a = 0 ↔ u ⬝ᵥ z = 0))
    (b : ℤ) (S : Finset α) (T : Finset β) (hs : S.card = T.card) (ht : T.card ≤ h)
    (D : α → ι → ℤ) (E : β → ι → ℤ)
    (hd : ∀ i j, D i j = 0 ∨ D i j = 1) (he : ∀ i j, E i j = 0 ∨ E i j = 1) :
    (∑ i ∈ S, (b + D i ⬝ᵥ a)) = (∑ i ∈ T, (b + E i ⬝ᵥ a)) ↔
      (∑ i ∈ S, D i ⬝ᵥ z) = (∑ i ∈ T, E i ⬝ᵥ z) := by
  let u := (∑ i ∈ S, D i) - ∑ i ∈ T, E i
  have bd (j : ι) : |u j| ≤ (h : ℤ) := by
    have f : 0 ≤ ∑ i ∈ S, D i j :=
      sum_nonneg fun i _ => by rcases hd i j with e|e <;> simp [e]
    have g : 0 ≤ ∑ i ∈ T, E i j :=
      sum_nonneg fun i _ => by rcases he i j with e|e <;> simp [e]
    have l : ∑ i ∈ S, D i j ≤ ∑ _i ∈ S, (1 : ℤ) :=
      sum_le_sum fun i _ => by rcases hd i j with e|e <;> simp [e]
    have r : ∑ i ∈ T, E i j ≤ ∑ _i ∈ T, (1 : ℤ) :=
      sum_le_sum fun i _ => by rcases he i j with e|e <;> simp [e]
    simp only [sum_const, nsmul_eq_mul, mul_one] at l r
    simp only [u, Pi.sub_apply, Finset.sum_apply, abs_le]
    omega
  simpa only [u, sub_dotProduct, sum_dotProduct, sub_eq_zero, sum_add_distrib,
    sum_const, hs, add_right_inj] using keep u bd

theorem NS.preserve {ι α : Type} [Fintype ι] [Fintype α] (h : ℕ)
    (a z : ι → ℤ) (b : ℤ) (D : α → ι → ℤ)
    (hd : ∀ i j, D i j = 0 ∨ D i j = 1)
    (keep : ∀ u : ι → ℤ, (∀ i, |u i| ≤ (h : ℤ)) → (u ⬝ᵥ a = 0 ↔ u ⬝ᵥ z = 0))
    (f g : α ↪ ℤ) (hf : ∀ i, f i = b + D i ⬝ᵥ a) (hg : ∀ i, g i = D i ⬝ᵥ z) :
    sizes (univ.image f) h = sizes (univ.image g) h := by
  classical
  unfold sizes
  congr 1
  · rw [NS.ordinary, NS.ordinary]
    apply NS.image_card
    intro x _ y _
    simp only [hf, hg]
    exact NS.agree h a z keep b (univ : Finset (Fin h)) univ rfl (by simp)
      (fun i => D (x i)) (fun i => D (y i)) (fun i => hd _) (fun i => hd _)
  · rw [NS.restricted, NS.restricted]
    apply NS.image_card
    intro S hS T hT
    simp only [hf,hg]
    have s := (mem_powersetCard.mp hS).2
    have t := (mem_powersetCard.mp hT).2
    exact NS.agree h a z keep b S T (s.trans t.symm) t.le D D hd hd

theorem NS.model (A : Finset ℤ) (h : ℕ) (hh : 0 < h) (ne : A.Nonempty) :
    ∃ B : Finset ℤ, B.card = A.card ∧ B ⊆ Icc (0 : ℤ) (witnessBound h A.card : ℤ) ∧
      sizes A h = sizes B h := by
  classical
  let b := A.min' ne
  have hb : b ∈ A := min'_mem A ne
  let I := A.erase b
  let a : ↥I → ℤ := fun i => i.val - b
  have ha (i : ↥I) : 0 < a i := by
    obtain ⟨hne,hi⟩ := mem_erase.mp i.property
    exact sub_pos.mpr (lt_of_le_of_ne (min'_le A i.val hi) hne.symm)
  obtain ⟨z,hz,keep⟩ := NS.compress h hh a ha
  let D : ↥A → ↥I → ℤ := fun i j => if i.val = j.val then 1 else 0
  have hd (i : ↥A) (j : ↥I) : D i j = 0 ∨ D i j = 1 := by unfold D; split <;> simp
  have dot (i : ↥A) (u : ↥I → ℤ) (hi : i.val ≠ b) :
      D i ⬝ᵥ u = u ⟨i.val,mem_erase.mpr ⟨hi,i.property⟩⟩ := by
    let k : ↥I := ⟨i.val,mem_erase.mpr ⟨hi,i.property⟩⟩
    have e : D i = Pi.single k 1 := by
      funext j
      simp [D,Pi.single_apply,k,Subtype.ext_iff,eq_comm]
    rw [e, single_dotProduct, one_mul]
  have zero (i : ↥A) (u : ↥I → ℤ) (hi : i.val = b) : D i ⬝ᵥ u = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [D,hi,Ne.symm (mem_erase.mp j.property).1]
  let f : ↥A ↪ ℤ := ⟨Subtype.val,Subtype.val_injective⟩
  have hf (i : ↥A) : f i = b + D i ⬝ᵥ a := by
    change i.val = _
    by_cases hi : i.val = b
    · rw [zero i a hi,add_zero,hi]
    · rw [dot i a hi]
      simp [a]
  have inj : Function.Injective (fun i => D i ⬝ᵥ z) := by
    intro i j e
    apply f.injective
    rw [hf, hf, add_right_inj]
    have r := NS.agree h a z keep b ({i} : Finset ↥A) ({j} : Finset ↥A)
      (by simp) (by rw [Finset.card_singleton]; omega) D D hd hd
    simpa using r.mpr (by simpa using e)
  let g : ↥A ↪ ℤ := ⟨fun i => D i ⬝ᵥ z,inj⟩
  have ef : univ.image f = A := by
    ext x
    simp [f]
  refine ⟨univ.image g,by rw [card_image_of_injective _ g.injective]; simp,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    change D i ⬝ᵥ z ∈ _
    rw [mem_Icc]
    by_cases hi : i.val = b
    · rw [zero i z hi]
      simp
    · rw [dot i z hi]
      have c : Fintype.card ↥I = A.card - 1 := by simp [I, card_erase_of_mem hb]
      have w := hz ⟨i.val,mem_erase.mpr ⟨hi,i.property⟩⟩
      rw [c] at w
      exact ⟨w.1.le,by simpa [witnessBound] using w.2⟩
  · have eq := NS.preserve h a z b D hd keep f g hf (fun _ => rfl)
    rwa [ef] at eq

theorem wishpool_solution : wishpool_target_prop := by
  intro h k hh hk pair
  constructor
  · intro hp
    obtain ⟨B,hB,he⟩ := mem_image.mp hp
    exact ⟨B,(mem_powersetCard.mp hB).2,he⟩
  · rintro ⟨A,ha,rfl⟩
    subst k
    obtain ⟨B,hB,hs,he⟩ := NS.model A h hh (card_pos.mp hk)
    exact mem_image.mpr ⟨B,mem_powersetCard.mpr ⟨hs,hB⟩,he.symm⟩
