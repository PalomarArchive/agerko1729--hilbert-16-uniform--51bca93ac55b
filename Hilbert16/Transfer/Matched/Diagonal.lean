module

public import Hilbert16.Transfer.Matched.Radial
public import Hilbert16.Transfer.Matched.AnnulusLimit

@[expose] public section

/-! Agreement of leading annulus coefficients on the overlap. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
open Transfer.Sector.Annulus (Grid)
open Added
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Added.Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ}
  {C : ℝ}

variable {q₀ : Option ℂ} {b d : ℝ} {y : Ordinary P m n} {a : ℂ} {e : Bool} {F : Added.Source U p f}

def walkH (q₀ : Option ℂ) (y : Ordinary P m n) (t : ℝ) : Input (P × Amps m) n :=
  ((y.1,y.2.1 ∘ Sum.inl),y.2.1 ∘ Sum.inr,ray q₀ y.2.2 t)

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
lemma unpackH (t : ℝ) : Added.input (walkH q₀ y t) = y := by
  have h : Sum.elim (y.2.1 ∘ Sum.inl) (y.2.1 ∘ Sum.inr)=y.2.1 := by funext j; cases j <;> rfl
  change (y.1,Sum.elim (y.2.1 ∘ Sum.inl) (y.2.1 ∘ Sum.inr),y.2.2)=y
  rw [h]

namespace Anchor
variable (h : Anchor e b q₀) (hb : 8*max 1 U.G.reach ≤ b)
  (hc : 0 < C) (hk : 1+2*U.G.s*U.G.K ≤ U.G.s*C) (hm : Margin E β C b)
  (hd : ‖y.2.2‖<width) (hp : y∈F.J)
  (ha : ‖y.2.1 ∘ Sum.inl‖*widthG S ≤ F.T.span) (hw : ‖y.2.1 ∘ Sum.inr‖*widthH β ≤ F.T.span)
include h hb hc hk hm hd hp ha hw

lemma regularH (hr : R ≤ F.D.r) :
    ∀ᶠ t in atTop,Added.Regular F e C R (level q₀ y.2.2 t) (walkH q₀ y t) := by
  have hh : 1 ≤ b := by linarith [le_max_left 1 U.G.reach]
  filter_upwards [h.track hh hc hd,h.data (ξ:=y.2.2),(h.escapes (ξ:=y.2.2)).approach.grows.eventually_ge_atTop 1]
    with t ht hg hu
  exact ⟨ht,⟨hb.trans_lt hg.1,hk⟩,hm.increase E β hg.1.le,by rwa [unpackH],ha,hw,hr,hu,
    le_mul_of_one_le_left (norm_nonneg _) (by norm_num)⟩

theorem nearH (out : Bool) : Transfer.Sector.LogCircle.Near (cterm F e q₀ y out 0) := by
  have ht := h.regularH hb hc hk hm hd hp ha hw le_rfl
  have B := h.focus hb U.G.pos (h.track (by linarith [le_max_left 1 U.G.reach]) hc hd)
  exact B.nearH (x:=walkH q₀ y) h.escapes ht (by simp only [unpackH]; exact tendsto_const_nhds) hp out

variable (hr : R ≤ F.D.r/8) (hs : Transfers (H C S E β f R) C b d (p,0))
    (hp' : dist (y.1,y.2.1 ∘ Sum.inl) (p,0) < d) (ha' : ‖y.2.1 ∘ Sum.inr‖ < d) (hu : ‖a‖ < d) (hv : ‖a‖ ≤ R)
include hr hs hp' ha' hu hv

theorem limitH : Tendsto (fun t => (H C S E β f R).finish (walkH q₀ y t,a)) atTop (𝓝 (csolH F e q₀ y a 0)) := by
  have ht := h.regularH hb hc hk hm hd hp ha hw (R:=R) (by linarith [F.D.pos])
  have B := h.focus hb U.G.pos (h.track (by linarith [le_max_left 1 U.G.reach]) hc hd)
  refine B.annulus (x:=walkH q₀ y) (a:=fun _ => a) h.escapes ht (by simp only [unpackH]; exact tendsto_const_nhds)
    hp hr ?_ tendsto_const_nhds
  filter_upwards [ht,h.data (ξ:=y.2.2)] with t ht hg
  exact ⟨hs e _ ⟨ht.track,hg.1,hp',ha'⟩ hu,hv⟩

theorem agreeH {e' : Bool} (h' : Anchor e' b q₀) : csolH F e q₀ y a 0 = csolH F e' q₀ y a 0 :=
  tendsto_nhds_unique (h.limitH hb hc hk hm hd hp ha hw hr hs hp' ha' hu hv)
    (h'.limitH hb hc hk hm hd hp ha hw hr hs hp' ha' hu hv)

end Anchor
end Hilbert16.Interior.Contour

