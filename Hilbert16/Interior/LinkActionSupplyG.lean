module

public import Hilbert16.Interior.LinkActionReady

@[expose] public section

/-! # Large-gain simple roots from the unbounded relative action test -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n : ℕ} {p : Q}

abbrev BeyondG (E : Profile n) (up : Bool) (f : KernelArg Q n → ℝ) (p : Q) :=
  Beyond ((Additive.kernel E up).field f) (GoodG E up f) p

theorem supplyG (B : Box Q n) (up : Bool) (hf : AnalyticAt ℝ B.f (p,0,0))
    (hb : BeyondG B.layers up B.f p) :
    ∃ O K ρ, ∃ A : Additive.Kit B O K ρ ρ, p ∈ O.U ∧ Bridge.Margins O ∧
      Bridge.Code {a | a.Channels Bridge.sourceRings} A.domain.U (endpoint ((Additive.kernel B.layers up).field B.f)) := by
  obtain ⟨R,hR,b,hb,hFar⟩ := hb
  let E := B.layers
  obtain ⟨H⟩ := lawG E up B.f p hf
  obtain ⟨r,hr,hr',⟨G⟩⟩ := root_envelope E hf (lt_min hR (lt_min H.pos (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨hR,hH,hs⟩ : r < R ∧ r < H.ε ∧ r < 1/2 := by simpa only [lt_min_iff] using hr'
  let d := Additive.cap E G.cap
  have hd : d ≤ G.cap := cap_le E.r G.pos.le
  have hv := hd.trans G.small
  obtain ⟨e,he,he',⟨M⟩⟩ := root_envelope E hf (show 0 < d from div_pos G.pos (Real.exp_pos _))
  have he'':= he'.trans_le hv
  obtain ⟨O,hp,hO,hK⟩ := Bridge.inner_domain (closedBall_mem_nhds p he)
  let A : Additive.Kit B O (closedBall p e) e e := ⟨M,hK,b,e,hb.le,he,(he''.trans hs).le⟩
  let a := Bridge.largeAtom A isClosed_closedBall hb (he''.trans hs) up
  refine ⟨O,_,_,A,hp,hO,ready (G := GoodG E up B.f) (p := p) (H := root E up B.f)
    hb he' hv hs A.domain a.extension ?_ ?_ (fun _ h => h.path.same) ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨ho,ha,hc,hz⟩ := (Additive.mem_inputBox _ A.positive A.G.pos _).mp hx
    obtain ⟨hl,hu,hw⟩ := (Additive.mem_domain _ _ A.pos.le).mp hc
    exact ⟨small_args.mpr ⟨mem_closedBall.mp (hK ho),ha.le.trans ((cap_le E.r M.pos.le).trans M.small),
      hw.le,hz.le.trans M.small⟩,hl.le,sub_pos.mpr hu⟩
  · intro x hx
    obtain ⟨hq,ha,_,hz⟩ := small_args.mp hx.1
    exact goodG E up G (hx.strict hb (hv.trans_lt hs)) (mem_closedBall.mpr (hq.trans hv)) ha (hz.trans hd)
  · intro y hy W hw
    simp only [Prod.dist_eq,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hy
    exact flatG G (hy.2.2.1.trans_lt (he''.trans hs)) hw (mem_closedBall.mpr (hy.1.trans he''.le))
      (hy.2.1.trans he''.le) (hy.2.2.2.trans he''.le)
  · exact fun _ _ h hg T hy => finiteG H h he'' hH.le hy T hg
  exact fun C q h hg => hFar C q le_rfl he'' hR h hg

end Hilbert16.Interior.Links.Action

