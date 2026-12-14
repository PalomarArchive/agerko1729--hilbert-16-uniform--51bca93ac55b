module

public import Hilbert16.Interior.LinkActionReady

@[expose] public section

/-! # Large-gain annuli from the unbounded relative action test -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {m n : ℕ} {p : Q} (S : Profile m) (E : Profile n) (β : Amplitudes n)

abbrev BeyondH (f : KernelArg (Q × Amplitudes m) n → ℝ) (p : Q) :=
  Beyond ((Additive.Annulus.kernel S E β).field f) (GoodH S E β f) (p,0)

theorem supplyH {f : KernelArg (Q × Amplitudes m) n → ℝ} (hE : Bridge.listed E)
    (hf : AnalyticAt ℝ f ((p,0),0,0)) (hb : BeyondH S E β f p) :
    ∃ O : Domain Q, ∃ K d ρ, ∃ G : Additive.Annulus.Kit f K d ρ ρ S E β, ∃ δ,
      p ∈ O.U ∧ Bridge.Margins O ∧ O.U ⊆ K ∧ 0 < δ ∧ δ < 1/2 ∧
      Bridge.Code {a | a.Channels Bridge.sourceRings} (G.dom O δ).U
        (endpoint ((Additive.Annulus.kernel S E β).field f)) := by
  obtain ⟨R,hR,a,ha,hFar⟩ := hb
  obtain ⟨c,hc,hc'⟩ := Additive.threshold E β
  let b := max a (2*c)
  have hb : 0 < b := ha.trans_le (le_max_left _ _)
  have hB : c ≤ b/2 := by dsimp only [b]; linarith [le_max_right a (2*c)]
  have slope v (hv : b/2 ≤ v) i := (hc' i).trans (mul_le_mul_of_nonneg_right (hB.trans hv) (E.positive i).le)
  obtain ⟨H⟩ := lawH S E β f p hE hf
  obtain ⟨r,hr,hr',⟨G⟩⟩ := small_envelope E hf (lt_min hR (lt_min H.pos (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨hR,hH,hs⟩ : r < R ∧ r < H.ε ∧ r < 1/2 := by simpa only [lt_min_iff] using hr'
  let d := min (r/Real.exp ‖S.r‖) (G.cap/Real.exp ‖β‖)
  have hd : d ≤ G.cap := (min_le_right _ _).trans (cap_le β G.pos.le)
  have hd' : 0 < d := lt_min (div_pos hr (Real.exp_pos _)) (div_pos G.pos (Real.exp_pos _))
  have hv := hd.trans G.small
  obtain ⟨e,he,he',⟨M⟩⟩ := small_envelope E hf hd'
  have he'' := he'.trans_le hv
  obtain ⟨O,hp,hO,hK⟩ := Bridge.inner_domain (closedBall_mem_nhds p he)
  let A : Additive.Annulus.Kit f (closedBall p e) e e e S E β := ⟨M,he,b,hb,slope b (half_lt_self hb).le⟩
  let t := Bridge.annulusAtom A isClosed_closedBall hK he (he''.trans hs)
  refine ⟨O,_,_,_,A,e,hp,hO,hK,he,he''.trans hs,ready (G := GoodH S E β f) (p := (p,0)) (H := layers S E β f)
    hb he' hv hs (A.dom O e) t.extension ?_ ?_ (fun _ h => h.path.same) ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨ho,ha,hf,hc,hz⟩ := (A.mem_dom O e x).mp hx
    obtain ⟨hl,hu,hw⟩ := (Additive.mem_domain _ _ he.le).mp hc
    refine ⟨small_args.mpr ⟨?_,hf.le.trans ((cap_le β M.pos.le).trans M.small),hw.le,hz.le.trans M.small⟩,hl.le,sub_pos.mpr hu⟩
    rw [Prod.dist_eq,dist_zero_right]
    exact max_le (mem_closedBall.mp (hK ho)) (ha.le.trans (cap_le S.r he.le))
  · intro x hx
    obtain ⟨hq,ha,_,hz⟩ := small_args.mp hx.1
    rw [Prod.dist_eq,dist_zero_right,max_le_iff] at hq
    refine goodH S E β G (sub_pos.mp hx.2.2)
      ⟨(hx.strict hb (hv.trans_lt hs)).toCorner,mem_closedBall.mpr (hq.1.trans hv),?_,?_,slope _ hx.2.1⟩ (hz.trans hd)
    · exact (le_div_iff₀ (Real.exp_pos _)).mp (hq.2.trans (min_le_left _ _))
    exact (le_div_iff₀ (Real.exp_pos _)).mp (ha.trans (min_le_right _ _))
  · intro y hy W hw
    simp only [Prod.dist_eq,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hy
    exact flatH G (hy.2.2.1.trans_lt (he''.trans hs)) hw (mem_closedBall.mpr (hy.1.1.trans he''.le))
      (hy.1.2.trans he''.le) (hy.2.1.trans (he'.le.trans hd)) (hy.2.2.2.trans (he'.le.trans hd))
  · exact fun _ _ h hg T hy => finiteH H h he'' hH.le hy T hg
  exact fun C q h hg => hFar C q (le_max_left _ _) he'' hR h hg

end Hilbert16.Interior.Links.Action

