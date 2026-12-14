module

public import Dulac.Dynamics.PlanarCrossing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Cutting periodic orbits at a stratified boundary

Lemma 12.35 and Theorem 12.36. The input is the boundary decomposition
of Lemma 12.34. All orbits to be cut are required to lie within the domain
of the subdivision.
-/

open Dulac Set Filter Topology

namespace Hilbert16.Geometry

noncomputable section

section Tangency

variable {V : Plane → Plane} {σ v : ℝ → Plane} {I : Set ℝ}

/-- The coefficient of the velocity along a tangent arc. -/
private def speed (u v : Plane) : ℝ := (u.1 * v.1 + u.2 * v.2) / (u.1 ^ 2 + u.2 ^ 2)

private lemma speed_denom {u : Plane} (hu : u ≠ 0) : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
  intro h
  apply hu
  have h₁ : u.1 = 0 := by nlinarith [sq_nonneg u.2]
  have h₂ : u.2 = 0 := by nlinarith [sq_nonneg u.1]
  exact Prod.ext h₁ h₂

private lemma speed_smul {u v : Plane} (hu : u ≠ 0) (h : det u v = 0) :
    speed u v • u = v := by
  have hd := speed_denom hu
  unfold det at h
  apply Prod.ext <;> dsimp [speed] <;> field_simp
  · linear_combination u.2 * h
  · linear_combination -u.1 * h

/-- A time-rescaled solution through a point of an entire orbit stays
on that orbit. The time-change rate need not be positive or nonzero. -/
theorem arc_on_orbit (hV : LocallyLipschitz V) {γ : ℝ → Plane}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) (hI : IsOpen I) (hIc : I.OrdConnected)
    {k : ℝ → ℝ} (hk : ContinuousOn k I)
    (hd : ∀ t ∈ I, HasDerivAt σ (k t • V (σ t)) t)
    {a b : ℝ} (ha : a ∈ I) (he : σ a = γ b) :
    ∀ t ∈ I, σ t = γ (b + ∫ s in a..t, k s) := by
  let θ : ℝ → ℝ := fun t => b + ∫ s in a..t, k s
  let η := γ ∘ θ
  have hθ (t : ℝ) (ht : t ∈ I) : HasDerivAt θ (k t) t :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hk.mono (hIc.uIcc_subset ha ht)).intervalIntegrable)
      (hk.stronglyMeasurableAtFilter hI t ht) (hk.continuousAt (hI.mem_nhds ht))).const_add b
  have hη (t : ℝ) (ht : t ∈ I) : HasDerivAt η (k t • V (η t)) t :=
    (hγ _).scomp t (hθ t ht)
  have hnear (t : ℝ) (ht : t ∈ I) (heq : σ t = η t) : σ =ᶠ[𝓝 t] η := by
    obtain ⟨K, U, hU, hL⟩ := hV (σ t)
    have hk' : ∀ᶠ u in 𝓝 t, ‖k u‖₊ < ‖k t‖₊ + 1 :=
      (hk.continuousAt (hI.mem_nhds ht)).nnnorm.eventually_lt continuousAt_const
        (lt_add_one _)
    refine ODE_solution_unique_of_eventually (v := fun u x => k u • V x)
      (s := fun _ => U) (K := (‖k t‖₊ + 1) * K) ?_ ?_ ?_ heq
    · exact hk'.mono fun u hu =>
        ((lipschitzWith_smul (k u)).comp_lipschitzOnWith hL).weaken (mul_le_mul_left hu.le K)
    · filter_upwards [hI.mem_nhds ht, (hd t ht).continuousAt hU] with u hu hu'
      exact ⟨hd u hu, hu'⟩
    · filter_upwards [hI.mem_nhds ht, (hη t ht).continuousAt (heq ▸ hU)] with u hu hu'
      exact ⟨hη u hu, hu'⟩
  have hcl : IsClopen {t : I | σ t = η t} := by
    constructor
    · exact isClosed_eq
        (continuous_iff_continuousAt.mpr fun t =>
          (hd t t.property).continuousAt.comp continuous_subtype_val.continuousAt)
        (continuous_iff_continuousAt.mpr fun t =>
          (hη t t.property).continuousAt.comp continuous_subtype_val.continuousAt)
    · exact isOpen_iff_mem_nhds.mpr fun t ht =>
        continuous_subtype_val.continuousAt.eventually (hnear _ t.property ht)
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hIc.isPreconnected
  have hu := hcl.eq_univ ⟨⟨a, ha⟩, by simpa [η, θ] using he⟩
  intro t ht
  exact show (⟨t, ht⟩ : I) ∈ {t : I | σ t = η t} from hu.symm ▸ mem_univ _

/-- Lemma 12.35(ii) for arcs meeting a periodic orbit, as used in
Theorem 12.36. -/
theorem tangent_arc_subset (hV : ContDiff ℝ 1 V) {C : Set Plane}
    (hC : IsPeriodicOrbit V C) (hI : IsOpen I) (hIc : I.OrdConnected)
    (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (hv : ContinuousOn v I)
    (ht : ∀ t ∈ I, V (σ t) ≠ 0 ∧ det (V (σ t)) (v t) = 0)
    (hmeet : (σ '' I ∩ C).Nonempty) : σ '' I ⊆ C := by
  let k := fun t => speed (V (σ t)) (v t)
  have hc : ContinuousOn (fun t => V (σ t)) I :=
    fun t ht => (hV.continuous.continuousAt.comp (hd t ht).continuousAt).continuousWithinAt
  have hk : ContinuousOn k I :=
    ((hc.fst.mul hv.fst).add (hc.snd.mul hv.snd)).div
      ((hc.fst.pow 2).add (hc.snd.pow 2)) (fun t h => speed_denom (ht t h).1)
  have hd' (t : ℝ) (h : t ∈ I) : HasDerivAt σ (k t • V (σ t)) t :=
    (hd t h).congr_deriv (speed_smul (ht t h).1 (ht t h).2).symm
  obtain ⟨γ, hγ, _, _, rfl⟩ := hC
  obtain ⟨_, ⟨a, ha, rfl⟩, b, hb⟩ := hmeet
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨_, (arc_on_orbit hV.locallyLipschitz hγ hI hIc hk hd' ha hb.symm t ht).symm⟩

end Tangency

def TransversePiece (V : Plane → Plane) (A : Set Plane) : Prop :=
  ∃ (I : Set ℝ) (σ v : ℝ → Plane), A = σ '' I ∧ I.OrdConnected ∧
    (∀ t ∈ I, HasDerivAt σ (v t) t) ∧ ContinuousOn v I ∧
    ∀ t ∈ I, det (V (σ t)) (v t) ≠ 0

def TangentPiece (V : Plane → Plane) (A : Set Plane) : Prop :=
  ∃ (I : Set ℝ) (σ v : ℝ → Plane), A = σ '' I ∧ IsOpen I ∧ I.OrdConnected ∧
    (∀ t ∈ I, HasDerivAt σ (v t) t) ∧ ContinuousOn v I ∧
    ∀ t ∈ I, V (σ t) ≠ 0 ∧ det (V (σ t)) (v t) = 0

/-- The geometric data used from Lemma 12.34, for a single field. Empty
pieces are permitted so the index spaces can be uniform in the field. -/
structure Subdivision (K : Set Plane) (α : Type) (n m : ℕ) (V : Plane → Plane) where
  cell : α → Set Plane
  open_cell : ∀ i, IsOpen (cell i)
  disjoint : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  vertical : ∀ x ∈ K, (V x).1 = 0 → x ∉ ⋃ i, cell i
  hit : Fin n → Set Plane
  tangent : Fin m → Set Plane
  hit_type : ∀ i, (hit i).Subsingleton ∨ TransversePiece V (hit i)
  tangent_type : ∀ i, TangentPiece V (tangent i)
  cover : ∀ x ∈ K, x ∉ ⋃ i, cell i → V x = 0 ∨ (∃ i, x ∈ hit i) ∨ (∃ i, x ∈ tangent i)

/-- Select the abscissa or the ordinate. -/
def axis (a : Bool) : Plane →L[ℝ] ℝ :=
  if a then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Every linear coordinate has a stationary point on a periodic orbit. -/
theorem stationary {V : Plane → Plane} {C : Set Plane} (hC : IsPeriodicOrbit V C)
    (l : Plane →L[ℝ] ℝ) : ∃ x ∈ C, l (V x) = 0 := by
  obtain ⟨x, hx, hm⟩ := hC.isCompact.exists_isMaxOn hC.isConnected.nonempty l.continuous.continuousOn
  obtain ⟨γ, hγ, _, _, rfl⟩ := hC
  obtain ⟨t, rfl⟩ := hx
  have hmax : IsLocalMax (l ∘ γ) t :=
    Eventually.of_forall fun s => hm (mem_range_self s)
  exact ⟨γ t, mem_range_self t, hmax.hasDerivAt_eq_zero (l.hasFDerivAt.comp_hasDerivAt t (hγ t))⟩

/-- Theorem 12.36(i). -/
theorem vertical_no_orbit {V : Plane → Plane} (hV : ContDiff ℝ 1 V)
    (h : ∀ x, (V x).1 = 0) (C : Set Plane) : ¬ IsPeriodicOrbit V C := by
  intro hC
  obtain ⟨x, hx, he⟩ := stationary hC (axis false)
  exact hC.ne_zero hV hx (Prod.ext (h x) he)

namespace Subdivision

variable {K : Set Plane} {α : Type} {n m : ℕ} {V : Plane → Plane} (S : Subdivision K α n m V)

def boundary := K \ ⋃ i, S.cell i

def exceptional : Set (Set Plane) :=
  {C | IsPeriodicOrbit V C ∧ ∃ i, (S.tangent i ∩ C).Nonempty}

theorem contains_tangent (hV : ContDiff ℝ 1 V) (i : Fin m) {C : Set Plane}
    (hC : IsPeriodicOrbit V C) (hi : (S.tangent i ∩ C).Nonempty) : S.tangent i ⊆ C := by
  obtain ⟨I, σ, v, he, ho, hc, hd, hv, ht⟩ := S.tangent_type i
  rw [he] at hi ⊢
  exact tangent_arc_subset hV hC ho hc hd hv ht hi

/-- Theorem 12.36(ii). Each tangency piece can account for at most one
exceptional orbit, regardless of the size of the orbit. -/
theorem exceptional_bound (hV : ContDiff ℝ 1 V) : S.exceptional.encard ≤ m := by
  choose i hi using (show ∀ C : S.exceptional, ∃ i, (S.tangent i ∩ C.val).Nonempty from
    fun C => C.property.2)
  have hinj : Function.Injective i := by
    intro C D he
    obtain ⟨x, hx, hxC⟩ := hi C
    have hxD := S.contains_tangent hV (i D) D.property.1 (hi D) (he ▸ hx)
    exact Subtype.ext (C.property.1.eq_of_meet D.property.1 hV.locallyLipschitz ⟨x, hxC, hxD⟩)
  exact (ENat.card_le_card_of_injective hinj).trans_eq (by simp)

theorem hit_subsingleton (hV : ContDiff ℝ 1 V) (i : Fin n) {C : Set Plane}
    (hC : IsPeriodicOrbit V C) : (C ∩ S.hit i).Subsingleton := by
  rcases S.hit_type i with hp | ⟨I, σ, v, he, hI, hd, hv, ht⟩
  · exact fun _ hx _ hy => hp hx.2 hy.2
  · rw [he]
    exact hC.one_crossing_image hV hI hd hv ht

theorem event_bound (hV : ContDiff ℝ 1 V) {C : Set Plane}
    (hC : IsPeriodicOrbit V C) (hnot : C ∉ S.exceptional) :
    (C ∩ S.boundary).encard ≤ n := by
  have h (x : ↥(C ∩ S.boundary)) : ∃ i, x.val ∈ S.hit i := by
    rcases S.cover x.val x.property.2.1 x.property.2.2 with he | hh | ⟨i, hi⟩
    · exact (hC.ne_zero hV x.property.1 he).elim
    · exact hh
    · exact (hnot ⟨hC, i, x.val, hi, x.property.1⟩).elim
  choose i hi using h
  have hinj : Function.Injective i := by
    intro x y he
    exact Subtype.ext (S.hit_subsingleton hV (i y) hC ⟨x.property.1, he ▸ hi x⟩
      ⟨y.property.1, hi y⟩)
  exact (ENat.card_le_card_of_injective hinj).trans_eq (by simp)

theorem event_nonempty {C : Set Plane} (hC : IsPeriodicOrbit V C) (hK : C ⊆ K) :
    (C ∩ S.boundary).Nonempty := by
  obtain ⟨x, hx, h⟩ := stationary hC (axis true)
  exact ⟨x, hx, hK hx, S.vertical x (hK hx) h⟩

end Subdivision

/-- The cyclic order is recorded with a marked first event. A letter
gives the connector axis, followed by the interior passage cell. -/
abbrev PassageWord (α : Type) (n : ℕ) := Σ k : Fin n, Fin (k.val + 1) → Bool × α

/-- Enumerate a finite set in one half-open fundamental interval,
including the first event once more at the end of the period. -/
private theorem enumerate_events {a T : ℝ} {n : ℕ} {E : Set ℝ}
    (he : E.encard ≤ n) (ha : a ∈ E) (hE : E ⊆ Ico a (a + T)) :
    ∃ k : Fin n, ∃ t : ℕ → ℝ, t 0 = a ∧ t (k.val + 1) = a + T ∧
      StrictMonoOn t (Iic (k.val + 1)) ∧ (∀ u, u ∈ E ↔ ∃ i < k.val + 1, t i = u) := by
  classical
  have hfin := finite_of_encard_le_coe he
  let s := hfin.toFinset
  have hsize : s.card ≤ n := by
    rw [hfin.encard_eq_coe_toFinset_card] at he
    exact_mod_cast he
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a, hfin.mem_toFinset.mpr ha⟩
  let k : Fin n := ⟨s.card - 1, by omega⟩
  have hk : s.card = k.val + 1 := by dsimp [k]; omega
  let e := s.orderEmbOfFin hk
  have hem (i) : e i ∈ E := hfin.mem_toFinset.mp (s.orderEmbOfFin_mem hk i)
  have hr : range e = E := (s.range_orderEmbOfFin hk).trans hfin.coe_toFinset
  let t := fun j => if h : j < k.val + 1 then e ⟨j, h⟩ else a + T
  have htm (i : Fin (k.val + 1)) : t i.val = e i := dite_eq_left i.isLt
  have hlast : t (k.val + 1) = a + T := dite_eq_right (lt_irrefl _)
  refine ⟨k, t, ?_, hlast, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hr.symm ▸ ha
    have := e.monotone (Fin.zero_le i)
    rw [hi] at this
    exact (htm 0).trans (le_antisymm this (hE (hem 0)).1)
  · intro i hi j hj hij
    have hi' : i < k.val + 1 := hij.trans_le hj
    rw [show t i = e ⟨i, hi'⟩ from htm ⟨i, hi'⟩]
    rcases lt_or_eq_of_le (show j ≤ k.val + 1 from hj) with hj' | rfl
    · rw [show t j = e ⟨j, hj'⟩ from htm ⟨j, hj'⟩]
      exact e.strictMono hij
    · rw [hlast]
      exact (hE (hem _)).2
  · intro u
    constructor
    · intro hu
      obtain ⟨i, hi⟩ := hr.symm ▸ hu
      exact ⟨i.val, i.isLt, (htm i).trans hi⟩
    · rintro ⟨i, hi, rfl⟩
      rw [show t i = e ⟨i, hi⟩ from htm ⟨i, hi⟩]
      exact hem _

/-- A coordinate with nonvanishing velocity parametrizes the connector
without repetitions. -/
theorem axis_injOn {γ : ℝ → Plane} {V : Plane → Plane} {l : Plane →L[ℝ] ℝ}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) {I : Set ℝ} (hI : I.OrdConnected)
    (hl : ∀ t ∈ I, l (V (γ t)) ≠ 0) : InjOn (l ∘ γ) I := by
  have hd (t) : HasDerivAt (l ∘ γ) (l (V (γ t))) t :=
    l.hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hc : Continuous (l ∘ γ) := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hlt (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) :
      (l ∘ γ) x ≠ (l ∘ γ) y := by
    intro he
    obtain ⟨u, hu, hz⟩ := exists_hasDerivAt_eq_zero hxy hc.continuousOn he (fun s _ => hd s)
    exact hl u (hI.out hx hy (Ioo_subset_Icc_self hu)) hz
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (hlt x y hx hy h he).elim
  · exact h
  · exact (hlt y x hy hx h he.symm).elim

namespace Subdivision

variable {K : Set Plane} {α : Type} {n m : ℕ} {V : Plane → Plane} (S : Subdivision K α n m V)

/-- A time subdivision of one simple traversal of the orbit. The
connector at each event is a regular graph over its specified axis.
The closed gap up to the next connector lies in the specified cell.
Connectors can be taken arbitrarily short with the same labels. -/
def Realizes (w : PassageWord α n) (C : Set Plane) : Prop :=
  ∃ (γ : ℝ → Plane) (T : ℝ) (t : ℕ → ℝ) (δ : ℝ),
    (∀ u, HasDerivAt γ (V (γ u)) u) ∧ range γ = C ∧ 0 < T ∧ Function.Periodic γ T ∧
    (∀ a, InjOn γ (Ico a (a + T))) ∧ 0 < δ ∧ t (w.1.val + 1) = t 0 + T ∧
    ∀ ε, 0 < ε → ε ≤ δ →
    ∀ i : Fin (w.1.val + 1), t i.val + ε < t (i.val + 1) - ε ∧
      (∀ u ∈ Icc (t i.val - ε) (t i.val + ε),
        (γ u ∈ S.boundary ↔ u = t i.val) ∧ axis (w.2 i).1 (V (γ u)) ≠ 0) ∧
      γ '' Icc (t i.val + ε) (t (i.val + 1) - ε) ⊆ S.cell (w.2 i).2

private theorem common_cell {A : Set Plane} (hA : IsConnected A)
    (h : A ⊆ ⋃ j, S.cell j) : ∃ i, A ⊆ S.cell i := by
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp (h hx)
  let B := ⋃ j : {j // j ≠ i}, S.cell j.val
  have ho : IsOpen B := isOpen_iUnion fun j => S.open_cell j.val
  have hd : Disjoint (S.cell i) B :=
    disjoint_iUnion_right.mpr fun j => S.disjoint _ _ j.property.symm
  have hs : A ⊆ S.cell i ∪ B := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (h hy)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion_of_mem ⟨j, he⟩ hj)
  exact ⟨i, hA.isPreconnected.subset_left_of_subset_union (S.open_cell i) ho hd hs ⟨x, hx, hi⟩⟩

private theorem connector_near (hV : ContDiff ℝ 1 V) {γ : ℝ → Plane}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    {C : Set Plane} (hC : IsPeriodicOrbit V C) (heq : range γ = C)
    (hfin : (C ∩ S.boundary).Finite) (a : ℝ) (ha : γ a ∈ S.boundary) :
    ∃ b : Bool, ∃ r > (0:ℝ), ∀ u ∈ Metric.ball a r,
      (γ u ∈ S.boundary ↔ u = a) ∧ axis b (V (γ u)) ≠ 0 := by
  have hmem (u : ℝ) : γ u ∈ C := heq ▸ mem_range_self u
  obtain ⟨b, hb⟩ : ∃ b, axis b (V (γ a)) ≠ 0 := by
    by_cases h : (V (γ a)).1 = 0
    · exact ⟨false, fun h' => hC.ne_zero hV (hmem a) (Prod.ext h h')⟩
    · exact ⟨true, h⟩
  have hn : ∀ᶠ u in 𝓝 a, axis b (V (γ u)) ≠ 0 :=
    ((axis b).continuous.continuousAt.comp
      (hV.continuous.continuousAt.comp (hγ a).continuousAt)).eventually_ne hb
  let B := (C ∩ S.boundary) \ {γ a}
  have hB : IsClosed B := hfin.sdiff.isClosed
  have havoid : ∀ᶠ u in 𝓝 a, γ u ∉ B :=
    (hγ a).continuousAt (hB.isOpen_compl.mem_nhds (by simp [B]))
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hn.and havoid)
  have hi : InjOn (axis b ∘ γ) (Metric.ball a r) :=
    axis_injOn hγ (convex_ball _ _).ordConnected (fun _ hu => (hs hu).1)
  refine ⟨b, r, hr, fun u hu => ⟨⟨fun hv => ?_, fun he => he ▸ ha⟩, (hs hu).1⟩⟩
  have he : γ u = γ a := by
    by_contra h
    exact (hs hu).2 ⟨⟨hmem u, hv⟩, h⟩
  exact hi hu (Metric.mem_ball_self hr) (congrArg (axis b) he)

/-- Theorem 12.36(iii). Cutting at the boundary gives a cyclic
subdivision with at most `n` connectors and as many interior passages. -/
theorem exists_word (hV : ContDiff ℝ 1 V) {C : Set Plane}
    (hC : IsPeriodicOrbit V C) (hK : C ⊆ K) (hnot : C ∉ S.exceptional) :
    ∃ w, S.Realizes w C := by
  classical
  have hb := S.event_bound hV hC hnot
  have hfin := finite_of_encard_le_coe hb
  obtain ⟨γ, hγ, hp, hn, heq⟩ := show IsPeriodicOrbit V C from hC
  have hmem (u : ℝ) : γ u ∈ C := heq ▸ mem_range_self u
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hγ u).continuousAt
  obtain ⟨T, hT, he⟩ := periods_eq_zmultiples hc hn hp
  have hper : Function.Periodic γ T :=
    show T ∈ periods γ from he.symm ▸ AddSubgroup.mem_zmultiples T
  have hinj := solution_injOn_period hV.locallyLipschitz hγ hT he
  obtain ⟨x, hx, hxb⟩ := S.event_nonempty hC hK
  obtain ⟨a, ha⟩ := heq.symm ▸ hx
  let E := Ico a (a + T) ∩ γ ⁻¹' S.boundary
  have hE : E.encard ≤ n := by
    rw [← ((hinj a).mono (show E ⊆ _ from inter_subset_left)).encard_image]
    exact (encard_mono (show γ '' E ⊆ C ∩ S.boundary from
      image_subset_iff.mpr fun _ hu => ⟨hmem _, hu.2⟩)).trans hb
  have haE : a ∈ E := ⟨⟨le_rfl, lt_add_of_pos_right _ hT⟩, show γ a ∈ _ from ha.symm ▸ hxb⟩
  obtain ⟨k, t, ht0, htT, ht, hm⟩ := enumerate_events hE haE inter_subset_left
  have htime (i : Fin (k.val + 1)) : t i.val ∈ E := (hm _).mpr ⟨i.val, i.isLt, rfl⟩
  have hlt (i : Fin (k.val + 1)) : t i.val < t (i.val + 1) :=
    ht i.isLt.le i.isLt (Nat.lt_succ_self _)
  choose b r hr hnear using (show ∀ i : Fin (k.val + 1), ∃ b : Bool, ∃ r > (0:ℝ),
    ∀ u ∈ Metric.ball (t i.val) r,
      (γ u ∈ S.boundary ↔ u = t i.val) ∧ axis b (V (γ u)) ≠ 0 from
    fun i => S.connector_near hV hγ hC heq hfin _ (htime i).2)
  have hcell (i : Fin (k.val + 1)) : ∃ j, γ '' Ioo (t i.val) (t (i.val + 1)) ⊆ S.cell j := by
    refine S.common_cell ((isConnected_Ioo (hlt i)).image _ hc.continuousOn) ?_
    rintro _ ⟨u, hu, rfl⟩
    by_contra h
    have hend : t (i.val + 1) ≤ a + T := by
      rw [← htT]
      exact ht.monotoneOn i.isLt (mem_Iic.mpr le_rfl) i.isLt
    have huE : u ∈ E := ⟨⟨(htime i).1.1.trans hu.1.le, hu.2.trans_le hend⟩,
      hK (hmem u), h⟩
    obtain ⟨j, hj, hju⟩ := (hm _).mp huE
    rw [← hju] at hu
    rcases le_or_gt j i.val with hji | hij
    · exact hu.1.not_ge (ht.monotoneOn hj.le i.isLt.le hji)
    · exact hu.2.not_ge (ht.monotoneOn i.isLt hj.le hij)
  choose c hc' using hcell
  have hsmall : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ i : Fin (k.val + 1),
      δ < r i ∧ δ < (t (i.val + 1) - t i.val) / 2 :=
    eventually_all.mpr fun i =>
      (eventually_lt_nhds (hr i)).and (eventually_lt_nhds (half_pos (sub_pos.mpr (hlt i))))
  obtain ⟨δ, hδ, hsmall⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨⟨k, fun i => (b i, c i)⟩, γ, T, t, δ, hγ, heq, hT, hper, hinj, hδ, ?_, ?_⟩
  · rw [ht0, htT]
  · intro ε hε hεδ i
    have hr' := hεδ.trans_lt (hsmall i).1
    have hgap := hεδ.trans_lt (hsmall i).2
    refine ⟨by linarith, fun u hu => hnear i u ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    · refine (image_mono ?_).trans (hc' i)
      intro u hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- Theorem 12.36(ii)–(iv), for the supplied boundary pieces. With a
finite cell index type, the passage words form a finite type as well. -/
theorem passage_words (hV : ContDiff ℝ 1 V) :
    {C | IsPeriodicOrbit V C ∧ C ⊆ K ∧ ¬ ∃ w, S.Realizes w C}.encard ≤ m := by
  refine (encard_mono ?_).trans (S.exceptional_bound hV)
  rintro C ⟨hC, hK, h⟩
  by_contra hnot
  exact h (S.exists_word hV hC hK hnot)

end Subdivision

end

end Hilbert16.Geometry
