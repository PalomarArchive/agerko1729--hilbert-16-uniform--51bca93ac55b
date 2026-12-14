module

public import Hilbert16.Interior.RapidLayers
public import Hilbert16.Interior.RapidUniform

@[expose] public section

/-! Displaced expansions for the unweighted scalar transfer
with damping on a faster scale than the elapsed time. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Relax
variable {Q : Type} {n : ℕ} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] (B : Damped Q n) {p : Q}

theorem rapid (hb : B.weighted = false) (hg : Bridge.listed B.layers)
    (h : AnalyticAt ℝ B.f (p,0,0)) : Rapid B p := by
  obtain ⟨G,k,hk⟩ := unit_with_one B hg
  obtain ⟨H⟩ := joint B G h
  obtain ⟨M⟩ := layers B G hg
  have ha : 4*(H.model 0).A ≤ G.s := by change 4*(G.s/4) ≤ G.s; linarith
  obtain ⟨V,ho,hv,hp,⟨A⟩⟩ := (H.model 0).rapid_reach M ha
  let F := (H.model 0).family.restrict V ho hv
  let D := Dual.form (coordinates Q) (Fin n)
  have hc : D.toC (p,0,0) = Dual.center (coordinates Q) (I := Fin n) p := by
    change ((coordinates Q).toC p,(Transfer.RealForm.scalar.pi (Fin n)).toC 0,Transfer.RealForm.scalar.toC 0) = _
    simp [Dual.center]
  have hi : ∀ᶠ y in 𝓝 (p,0,0), D.toC y ∈ V :=
    (D.toC.continuous.tendsto _).eventually (ho.mem_nhds (hc.symm ▸ hp))
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp hi
  let e := min (r/2) (H.ε/2)
  have h₁ : e < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have h₂ : e < H.ε := (min_le_right _ _).trans_lt (half_lt_self H.pos)
  refine ⟨e,lt_min (half_pos hr) (half_pos H.pos),?_⟩
  intro N z C q T S ht hs hh hgood
  obtain ⟨K,hK⟩ := hh.key
  have hj : D.toC K.value ∈ V := he (hK.trans_lt h₁)
  obtain ⟨a,ha⟩ := rapid_clock S T W L F ht hs (small B G hk A) A K.hol (K.starts.symm ▸ hj)
  have hu : Step C q (fun x => endpoint B.F x / Dual.scale H.T) := by
    refine ⟨_,_,ha,?_⟩
    filter_upwards [(high C q W S).eventually_gt_atTop 0,(high C q L T).eventually_gt_atTop 0,
      (K.limit.dist tendsto_const_nhds).eventually_lt_const (hK.trans_lt h₂),hgood] with y hw hl hy hh
    let x := arg C q y
    change 0 < L x at hl
    change 0 < W x at hw
    obtain ⟨u,hi,h₁,h₀⟩ := (actual B hb hl.ne' (hh.mono h₂.le)).2
    have hd := (principal B G (div_pos hw hl)).margin
    have hm : Dual.Margin (profile B) (W x / L x) (rateFloor B G) :=
      ⟨hd.damp,hd.sign,fun i h => by linarith only [hd.speed i h,H.positive]⟩
    have hf := H.read 0 hm hl hy.le hi h₀
    rw [h₁] at hf
    rw [action_eq,action_eq,K.same]
    simp only [comp_apply,← map_add]
    change F.endpt ((↑(W x)/↑(L x),↑(L x)),D.toC (keyMap x)) = _
    rw [sub_zero,Complex.ofReal_div] at hf
    exact hf
  have hr := hu.packet.map (U := fun y : ℝ => y*Dual.scale H.T) (fun _ => analyticAt_id.mul analyticAt_const)
  have hf : Step C q (endpoint B.F) := hr.congr (.of_forall fun _ => div_mul_cancel₀ _ (Dual.scale_pos H.T).ne')
  exact (hf.done (hgood.mono fun _ h => analytic_endpoint h.1)).read

end Hilbert16.Interior.Links.Relax

