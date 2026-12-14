module

public import Hilbert16.Assembly.Box
public import Hilbert16.Rank.Division
public import Dulac.Dynamics.Transitions

@[expose] public section

/-! # A positive-time passage between two marked cuts -/

namespace Hilbert16.Holonomy

open Dulac Filter Set Function
open scoped Topology

noncomputable section

variable {V : Plane → Plane} {x y : Plane} {T : ℝ}

theorem Arc.hit (A : Arc V x T) (hT : 0 < T) (he : A.flow (0,T) = y) (hy : V y ≠ 0) :
    ∃ (H τ : ℝ → ℝ), H 0 = 0 ∧ τ 0 = T ∧ AnalyticAt ℝ H 0 ∧ AnalyticAt ℝ τ 0 ∧
      ∀ᶠ r in 𝓝 (0:ℝ), Travels V (sectionAt V x) A.flow τ r ∧
        A.flow (r,τ r) = sectionAt V y (H r) := by
  let v := Rotation.J (V y)
  have ht := right_mem_Icc.mpr hT.le
  have hv : det (V y) v ≠ 0 := (Rotation.det_J_pos hy).ne'
  have hn : v ≠ 0 := fun h => hv (by simp [h,det])
  let g := fun p => det (A.flow p) v
  have h := A.analytic ht
  have hg : AnalyticAt ℝ g (0,T) :=
    ((analyticAt_fst.comp h).mul analyticAt_const).sub ((analyticAt_snd.comp h).mul analyticAt_const)
  have hd : deriv (fun t => g (0,t)) T ≠ 0 := by
    have hs := (A.run.self_of_nhds.2 _ (A.interval ht)).2
    have hh := (Rotation.det_deriv hs (hasDerivAt_const T v)).deriv
    simp [he,det] at hh
    exact hh.symm ▸ hv
  obtain ⟨τ,hτ,hτa,hh,_⟩ := analytic_event hg hd
  let H := fun r => Rotation.coord y v (A.flow (r,τ r))
  have hH : AnalyticAt ℝ H 0 :=
    (Rotation.coord_analytic ..).comp (h.comp_of_eq (analyticAt_id.prod hτa) (by rw [hτ]))
  have hpos : τ 0 ∈ Ioo 0 (T+A.δ) := by rw [hτ]; exact ⟨hT,lt_add_of_pos_right _ A.pos⟩
  refine ⟨H,τ,by simp [H,hτ,he,Rotation.coord],hτ,hH,hτa,?_⟩
  filter_upwards [A.run,hh,hτa.eventually_analyticAt,hτa.continuousAt (isOpen_Ioo.mem_nhds hpos)]
    with r hr hh ha hp
  have hsub : Icc 0 (τ r) ⊆ Ioo (-A.δ) (T+A.δ) :=
    fun _ h => ⟨(neg_neg_of_pos A.pos).trans_le h.1,h.2.trans_lt hp.2⟩
  refine ⟨⟨hp.1,ha,hr.1,fun t h => (hr.2 _ (hsub h)).1,fun t h => (hr.2 _ (hsub h)).2⟩,?_⟩
  exact (Rotation.point_coord hn (hh.trans (congrArg (fun z => det z v) he))).symm

/-- Flow germs that agree at the section agree on a two-sided
time buffer. The offset permits use at either end of a link. -/
theorem Arc.agree (A : Arc V x T) (B : Box V y) (ha : AnalyticOnNhd ℝ V univ)
    {H τ : ℝ → ℝ} (hH : ContinuousAt H 0) (hτ : ContinuousAt τ 0)
    (he : H 0 = 0) (ht : τ 0 ∈ Icc 0 T)
    (h : ∀ᶠ r in 𝓝 (0:ℝ), A.flow (r,τ r) = sectionAt V y (H r)) :
    ∀ᶠ q in 𝓝 (0:Plane), A.flow (q.1,q.2 + τ q.1) = B.flow (H q.1,q.2) := by
  let d := min A.δ B.δ / 2
  have hd : 0 < d := half_pos (lt_min A.pos B.pos)
  have ha' : 2*d ≤ A.δ := by dsimp [d]; linarith [min_le_left A.δ B.δ]
  have hb' : 2*d ≤ B.δ := by dsimp [d]; linarith [min_le_right A.δ B.δ]
  have hlim : Tendsto H (𝓝 0) (𝓝 0) := by simpa only [he] using hH.tendsto
  have hh : τ 0 ∈ Ioo (-d) (T+d) := by constructor <;> linarith [ht.1,ht.2]
  have hall : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc (-d) d, A.flow (r,t+τ r) = B.flow (H r,t) := by
    filter_upwards [A.run,hlim.eventually B.run,hτ (isOpen_Ioo.mem_nhds hh),h] with r hA hB hτ' h₀
    apply eq_near ha hd
    · intro t ht'
      have htime : t+τ r ∈ Ioo (-A.δ) (T+A.δ) := by
        constructor <;> linarith [ht'.1,ht'.2,hτ'.1,hτ'.2]
      exact (((hA.2 _ htime).2.scomp t ((hasDerivAt_id' t).add_const _))).congr_deriv (one_smul _ _)
    · intro t ht'
      exact (hB.2 t (by constructor <;> linarith [ht'.1,ht'.2])).2
    simpa only [zero_add] using h₀.trans hB.1.symm
  filter_upwards [prod_mem_nhds hall (Icc_mem_nhds (neg_neg_of_pos hd) hd)] with q hq
  exact hq.1 _ hq.2

/-- The link transports transverse coordinates. Its matching
locus near the reference endpoints consists of actual runs. -/
structure Link (B : Box V x) (D : Box V y) (U : Set Plane) where
  H : ℝ → ℝ
  ψ : Plane → Plane
  τ : ℝ → ℝ
  analytic : AnalyticAt ℝ H 0
  zero : H 0 = 0
  travels : ∀ᶠ r in 𝓝 (0:ℝ), Travels V (sectionAt V x) ψ τ r ∧
    ψ (r,τ r) = sectionAt V y (H r)
  realizes : ∀ᶠ p in 𝓝 (x,y), H (B.ξ p.1) = D.ξ p.2 → Surface.Runs V U p.1 p.2

theorem link (B : Box V x) (D : Box V y) (ha : AnalyticOnNhd ℝ V univ) (hn : V y ≠ 0)
    {U : Set Plane} (ho : IsOpen U) (hu : Surface.Runs V U x y) : Nonempty (Link B D U) := by
  obtain ⟨T,γ,hT,h₀,hy,hγ⟩ := hu
  obtain ⟨A,hA⟩ := arc ha hT.le h₀ (fun t ht => (hγ t ht).1)
  obtain ⟨H,τ,hH,hτ,hHa,hτa,he⟩ := A.hit hT ((hA _ (right_mem_Icc.mpr hT.le)).trans hy) hn
  have hB : ∀ᶠ q in 𝓝 (0:Plane), A.flow q = B.flow q := by
    have h := A.agree B ha (H := id) (τ := fun _ => 0) continuousAt_id continuousAt_const rfl
      (left_mem_Icc.mpr hT.le) (A.run.mono fun _ h => h.1)
    simpa using h
  have hD := A.agree D ha hHa.continuousAt hτa.continuousAt hH
    (hτ.symm ▸ right_mem_Icc.mpr hT.le) (he.mono fun _ h => h.2)
  let r := fun p : Plane × Plane => B.ξ p.1
  let u := fun p : Plane × Plane => (B.coord p.1).2
  let w := fun p : Plane × Plane => (D.coord p.2).2
  let v := fun p => w p + τ (r p)
  let p₀ := (x,y)
  have hr : r p₀ = 0 := B.ξ₀
  have hu₀ : u p₀ = 0 := congrArg Prod.snd B.zero
  have hw₀ : w p₀ = 0 := congrArg Prod.snd D.zero
  have hv₀ : v p₀ = T := by simp [v,hw₀,hr,hτ]
  have cr : ContinuousAt r p₀ := B.analyticξ.continuousAt.comp_of_eq continuousAt_fst rfl
  have cu : ContinuousAt u p₀ := B.analytic.continuousAt.snd.comp_of_eq continuousAt_fst rfl
  have cw : ContinuousAt w p₀ := D.analytic.continuousAt.snd.comp_of_eq continuousAt_snd rfl
  have cv : ContinuousAt v p₀ := cw.add (hτa.continuousAt.comp_of_eq cr hr)
  have hpos := cu.eventually_lt cv (by rw [hu₀,hv₀]; exact hT)
  have hin : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc (u p) (v p),
      t ∈ Ioo (-A.δ) (T+A.δ) ∧ A.flow (r p,t) ∈ U := by
    let F := fun q : (Plane × Plane) × ℝ => (r q.1,u q.1+q.2*(v q.1-u q.1))
    have hh : ∀ᶠ p in 𝓝 p₀, ∀ b ∈ Icc (0:ℝ) 1,
        (F (p,b)).2 ∈ Ioo (-A.δ) (T+A.δ) ∧ A.flow (F (p,b)) ∈ U := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro b hb
      have ht : b*T ∈ Icc 0 T := ⟨mul_nonneg hb.1 hT.le,mul_le_of_le_one_left hT.le hb.2⟩
      have hc : ContinuousAt F (p₀,b) :=
        (cr.comp_of_eq continuousAt_fst rfl).prodMk ((cu.comp_of_eq continuousAt_fst rfl).add
          (continuousAt_snd.mul ((cv.sub cu).comp_of_eq continuousAt_fst rfl)))
      have hF : F (p₀,b) = (0,b*T) := by simp [F,hr,hu₀,hv₀]
      have hm := (A.analytic ht).continuousAt (ho.mem_nhds ((hA _ ht).symm ▸ (hγ _ ht).2))
      have hm' : ∀ᶠ q in 𝓝 ((0:ℝ),b*T), q.2 ∈ Ioo (-A.δ) (T+A.δ) :=
        continuousAt_snd (isOpen_Ioo.mem_nhds (A.interval ht))
      exact (show Tendsto F (𝓝 (p₀,b)) (𝓝 (0,b*T)) from hF ▸ hc.tendsto).eventually
        (hm'.and hm)
    filter_upwards [hh,hpos] with p hp hp' t ht
    have hp'' : 0 < v p-u p := sub_pos.mpr hp'
    have hm := hp ((t-u p)/(v p-u p)) ⟨div_nonneg (sub_nonneg.mpr ht.1) hp''.le,
      (div_le_one hp'').mpr (sub_le_sub_right ht.2 _)⟩
    simpa [F,div_mul_cancel₀ _ hp''.ne'] using hm
  have hb : Tendsto (fun p : Plane × Plane => B.coord p.1) (𝓝 p₀) (𝓝 0) :=
    (B.zero ▸ B.analytic.continuousAt.tendsto).comp continuousAt_fst
  have hd : Tendsto (fun p => (r p,w p)) (𝓝 p₀) (𝓝 (0:Plane)) := by
    have hh := (cr.prodMk cw).tendsto
    simpa [hr,hw₀,show ((0,0):Plane) = 0 from rfl] using hh
  refine ⟨⟨H,A.flow,τ,hHa,hH,he,?_⟩⟩
  filter_upwards [hpos,hin,hb.eventually hB,hd.eventually hD,(hr ▸ cr.tendsto).eventually A.run,
    continuousAt_fst.tendsto.eventually B.right,continuousAt_snd.tendsto.eventually D.right]
    with p hp hm h₁ h₂ h₃ h₄ h₅ heq
  refine ⟨v p-u p,(fun t => A.flow (r p,t+u p)),sub_pos.mpr hp,?_,?_,?_⟩
  · simp only [zero_add]
    exact h₁.trans h₄
  · simp only [sub_add_cancel]
    have hh : (H (r p),w p) = D.coord p.2 := Prod.ext heq rfl
    exact h₂.trans ((congrArg D.flow hh).trans h₅)
  intro t ht
  obtain ⟨ht',ht''⟩ := hm (t+u p) (by constructor <;> linarith [ht.1,ht.2])
  have hsol := ((h₃.2 _ ht').2.scomp t ((hasDerivAt_id' t).add_const (u p)))
  exact ⟨hsol.congr_deriv (one_smul _ _),ht''⟩

namespace Link

variable {B : Box V x} {D : Box V y} {U : Set Plane} (L : Link B D U)

def residual (p : Plane × Plane) := L.H (B.ξ p.1) - D.ξ p.2

theorem analytic_residual : AnalyticAt ℝ L.residual (x,y) :=
  ((L.analytic.comp_of_eq B.analyticξ B.ξ₀).comp_of_eq analyticAt_fst rfl).sub
    (D.analyticξ.comp_of_eq analyticAt_snd rfl)

theorem regular : fderiv ℝ L.residual (x,y) ≠ 0 := by
  let c := fun t => (x,sectionAt V y t)
  have hc : HasDerivAt c (0,Rotation.J (V y)) 0 := (hasDerivAt_const _ _).prodMk (sectionD y 0)
  have hc₀ : c 0 = (x,y) := Prod.ext rfl (section_zero _)
  have hd := L.analytic_residual.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc₀.symm
  have hξ := D.analyticξ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (sectionD (V := V) y 0) (section_zero y).symm
  have he := hd.unique (hξ.const_sub (L.H (B.ξ x)))
  rw [D.derivative] at he
  intro h
  rw [h] at he
  simp at he

/-- The off-locus identity follows from a regular residual vanishing
on nearby physical passages. -/
theorem factor {F : Plane × Plane → ℝ} (ha : AnalyticAt ℝ F (x,y))
    (hn : fderiv ℝ F (x,y) ≠ 0)
    (he : ∀ᶠ p in 𝓝 (x,y), Surface.Runs V U p.1 p.2 → F p = 0) :
    ∃ w : Plane × Plane → ℝ, AnalyticAt ℝ w (x,y) ∧ w (x,y) ≠ 0 ∧
      ∀ᶠ p in 𝓝 (x,y), F p = w p * L.residual p := by
  apply mismatch_factor ha L.analytic_residual (by simp [residual,L.zero]) hn L.regular
  filter_upwards [L.realizes,he] with p hp he' h
  exact he' (hp (sub_eq_zero.mp h))

end Link

end
end Hilbert16.Holonomy
