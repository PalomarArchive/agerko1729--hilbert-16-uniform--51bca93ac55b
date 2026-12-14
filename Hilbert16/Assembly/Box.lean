module

public import Hilbert16.Rank.Multiplier

@[expose] public section

/-!
# Analytic transverse coordinates at a regular cut (§13.8)

Use a straight normal section and elapsed time as coordinates.
The same flow box works for both links incident at a cut.
-/

namespace Hilbert16.Holonomy

open Dulac Filter Set Function
open scoped Topology ContDiff

noncomputable section

variable {V : Plane → Plane}

def sectionAt (V : Plane → Plane) (x : Plane) := Rotation.point x (Rotation.J (V x))

@[simp] theorem section_zero (x : Plane) : sectionAt V x 0 = x := Rotation.point_zero ..

theorem sectionD (x : Plane) (t : ℝ) : HasDerivAt (sectionAt V x) (Rotation.J (V x)) t :=
  (((hasDerivAt_id' t).smul_const _).const_add x).congr_deriv (one_smul _ _)

/-- A marked reference arc with an open time buffer on either side. -/
structure Arc (V : Plane → Plane) (x : Plane) (T : ℝ) where
  flow : Plane → Plane
  δ : ℝ
  pos : 0 < δ
  run : ∀ᶠ r in 𝓝 (0:ℝ), flow (r,0) = sectionAt V x r ∧
    ∀ t ∈ Ioo (-δ) (T+δ), AnalyticAt ℝ flow (r,t) ∧
      HasDerivAt (fun s => flow (r,s)) (V (flow (r,t))) t

variable {x : Plane} {T : ℝ}

theorem arc (ha : AnalyticOnNhd ℝ V univ) (hT : 0 ≤ T) {γ : ℝ → Plane}
    (h₀ : γ 0 = x) (hd : ∀ t ∈ Icc 0 T, HasDerivAt γ (V (γ t)) t) :
    ∃ A : Arc V x T, ∀ t ∈ Icc 0 T, A.flow (0,t) = γ t := by
  let F := fun p : ℝ × Plane => V p.2
  have h : ∀ t ∈ Icc 0 T, GermFlow.Solution F 0 γ t :=
    fun t ht => ⟨hd _ ht,(ha _ (mem_univ _)).comp_of_eq analyticAt_snd rfl⟩
  obtain ⟨f,U,hU,δ,hδ,href,hf⟩ := GermFlow.analytic_along 0 hT h
  let k := fun r => ((0:ℝ),sectionAt V x r)
  have hk (r) : AnalyticAt ℝ k r := analyticAt_const.prod (Rotation.point_analytic ..)
  have he : k 0 = (0,γ 0) := by simp [k,h₀]
  let g := fun p : Plane => f (k p.1,p.2)
  have hrun : ∀ᶠ r in 𝓝 (0:ℝ), g (r,0) = sectionAt V x r ∧
      ∀ t ∈ Ioo (-δ) (T+δ), AnalyticAt ℝ g (r,t) ∧
        HasDerivAt (fun s => g (r,s)) (V (g (r,t))) t := by
    filter_upwards [(hk 0).continuousAt (he.symm ▸ hU)] with r hr
    refine ⟨(hf _ hr).1,fun t ht => ?_⟩
    obtain ⟨ha,hd,_⟩ := (hf _ hr).2 _ ht
    exact ⟨ha.comp_of_eq (((hk r).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl,hd⟩
  exact ⟨⟨g,δ,hδ,hrun⟩,fun t ht => by simpa [g,he] using href t ht⟩

theorem Arc.interval (A : Arc V x T) : Icc 0 T ⊆ Ioo (-A.δ) (T+A.δ) :=
  fun _ h => ⟨(neg_neg_of_pos A.pos).trans_le h.1,h.2.trans_lt (lt_add_of_pos_right _ A.pos)⟩

theorem Arc.base (A : Arc V x T) : A.flow 0 = x := A.run.self_of_nhds.1.trans (section_zero x)

theorem Arc.analytic (A : Arc V x T) {t} (ht : t ∈ Icc 0 T) : AnalyticAt ℝ A.flow (0,t) :=
  (A.run.self_of_nhds.2 _ (A.interval ht)).1

theorem Arc.derivative (A : Arc V x T) (hT : 0 ≤ T) (w : Plane) :
    fderiv ℝ A.flow 0 w = w.1 • Rotation.J (V x) + w.2 • V x := by
  let L := fderiv ℝ A.flow 0
  have h₀ := left_mem_Icc.mpr hT
  have ha := (A.analytic h₀).differentiableAt
  have h₁ : L (1,0) = Rotation.J (V x) := by
    have h := ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ (0:ℝ))) rfl
    exact h.unique ((sectionD x 0).congr_of_eventuallyEq (A.run.mono fun _ h => h.1))
  have h₂ : L (0,1) = V x := by
    have h := (Dulac.Periodic.time_derivative ha).unique (A.run.self_of_nhds.2 _ (A.interval h₀)).2
    exact h.trans (congrArg V A.base)
  change L w = _
  rw [← h₁,← h₂,← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

structure Box (V : Plane → Plane) (x : Plane) extends Arc V x 0 where
  coord : Plane → Plane
  zero : coord x = 0
  analytic : AnalyticAt ℝ coord x
  left : ∀ᶠ q in 𝓝 (0:Plane), coord (flow q) = q
  right : ∀ᶠ y in 𝓝 x, flow (coord y) = y

theorem box (ha : AnalyticOnNhd ℝ V univ) (hn : V x ≠ 0) : Nonempty (Box V x) := by
  let γ := fun t : ℝ => x+t • V x
  have h₀ : γ 0 = x := by simp [γ]
  have hd : ∀ t ∈ Icc 0 0, HasDerivAt γ (V (γ t)) t := by
    intro t ht
    have ht' := le_antisymm ht.2 ht.1
    subst t
    rw [h₀]
    exact (((hasDerivAt_id' 0).smul_const (V x)).const_add x).congr_deriv (one_smul _ _)
  obtain ⟨A,_⟩ := arc ha le_rfl h₀ hd
  let L := fderiv ℝ A.flow 0
  have hi : Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have he : w.1 • Rotation.J (V x) + w.2 • V x = 0 := (A.derivative le_rfl w).symm.trans hw
    have h := congrArg (det (V x)) he
    have h' : w.1 * det (V x) (Rotation.J (V x)) = 0 := by
      simp [det,-mul_eq_zero] at h ⊢
      linear_combination h
    have h₁ := (mul_eq_zero.mp h').resolve_right (Rotation.det_J_pos hn).ne'
    rw [h₁,zero_smul,zero_add,smul_eq_zero] at he
    exact Prod.ext h₁ (he.resolve_right hn)
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩).toContinuousLinearEquiv
  have ha' : AnalyticAt ℝ A.flow 0 := A.analytic ⟨le_rfl,le_rfl⟩
  have hd' : HasFDerivAt A.flow (e : Plane →L[ℝ] Plane) 0 := ha'.differentiableAt.hasFDerivAt
  have hc := ha'.contDiffAt (n := ω)
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' hd' hω
  let c := hc.localInverse hd' hω
  have hl : ∀ᶠ q in 𝓝 (0:Plane), c (A.flow q) = q := hs.eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (A.flow 0), A.flow (c y) = y := hs.eventually_right_inverse
  have hb : AnalyticAt ℝ c (A.flow 0) := (hc.to_localInverse hd' hω).analyticAt
  have he := hl.self_of_nhds
  rw [A.base] at hr hb he
  exact ⟨⟨A,c,he,hb,hl,hr⟩⟩

theorem eq_near (ha : AnalyticOnNhd ℝ V univ) {f g : ℝ → Plane} {d : ℝ} (hd : 0 < d)
    (hf : ∀ t ∈ Icc (-d) d, HasDerivAt f (V (f t)) t)
    (hg : ∀ t ∈ Icc (-d) d, HasDerivAt g (V (g t)) t)
    (he : f 0 = g 0) : EqOn f g (Icc (-d) d) := by
  have cf : ContinuousOn f (Icc (-d) d) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc (-d) d) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  let K := f '' Icc (-d) d ∪ g '' Icc (-d) d
  have hk : IsCompact K := (isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg)
  obtain ⟨L,hL⟩ := (ha.contDiff (n := 1)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => V) (s := fun _ => K) (fun _ _ => hL)
    ⟨neg_neg_of_pos hd,hd⟩ cf (fun _ ht => hf _ (Ioo_subset_Icc_self ht))
    (fun t ht => Or.inl ⟨t,Ioo_subset_Icc_self ht,rfl⟩)
    cg (fun _ ht => hg _ (Ioo_subset_Icc_self ht)) (fun t ht => Or.inr ⟨t,Ioo_subset_Icc_self ht,rfl⟩) he

namespace Box

variable (B : Box V x)

def ξ (y : Plane) := (B.coord y).1

theorem analyticξ : AnalyticAt ℝ B.ξ x := analyticAt_fst.comp B.analytic

@[simp] theorem ξ₀ : B.ξ x = 0 := congrArg Prod.fst B.zero

theorem derivative : fderiv ℝ B.ξ x (Rotation.J (V x)) = 1 := by
  have h₁ : (fun r => B.ξ (sectionAt V x r)) =ᶠ[𝓝 0] (fun r => r) := by
    have hc : Tendsto (fun r : ℝ => (r,(0:ℝ))) (𝓝 0) (𝓝 (0:Plane)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [hc.eventually B.left,B.run] with r h he
    rw [← he.1]
    exact congrArg Prod.fst h
  exact (B.analyticξ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (sectionD x 0) (section_zero x).symm).unique ((hasDerivAt_id' 0).congr_of_eventuallyEq h₁)

theorem plaque (ha : AnalyticOnNhd ℝ V univ) {C : Set Plane}
    (hc : IsPeriodicOrbit V C) (hx : x ∈ C) : ∀ᶠ y in 𝓝 x, B.ξ y = 0 → y ∈ C := by
  obtain ⟨γ,hγ,_,_,rfl⟩ := hc
  obtain ⟨a,h₀⟩ := hx
  let d := B.δ/2
  have hd : 0 < d := half_pos B.pos
  have he : EqOn (fun t => B.flow (0,t)) (fun t => γ (t+a)) (Icc (-d) d) := by
    apply eq_near ha hd
    · intro t ht
      exact (B.run.self_of_nhds.2 t (by dsimp [d] at ht; constructor <;> linarith [ht.1,ht.2,B.pos])).2
    · exact fun t _ => solution_shift hγ a t
    simpa [h₀,show ((0,0):Plane) = 0 from rfl] using B.toArc.base
  have hsmall : ∀ᶠ y in 𝓝 x, (B.coord y).2 ∈ Icc (-d) d :=
    B.analytic.continuousAt.snd (by dsimp only; rw [B.zero]; exact Icc_mem_nhds (neg_neg_of_pos hd) hd)
  filter_upwards [B.right,hsmall] with y hy ht hz
  have hpair : B.coord y = (0,(B.coord y).2) := Prod.ext hz rfl
  exact ⟨_,(he ht).symm.trans ((congrArg B.flow hpair.symm).trans hy)⟩

end Box

end
end Hilbert16.Holonomy
