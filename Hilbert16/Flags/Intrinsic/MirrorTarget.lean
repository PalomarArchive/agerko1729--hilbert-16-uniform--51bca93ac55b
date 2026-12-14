module

public import Hilbert16.Flags.Intrinsic.MirrorZone
public import Hilbert16.Flags.Segment.Border

@[expose] public section

/-! Reflect a target without changing its real jets.
The reality of the background is only required locally. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags
open Complexify
namespace Gaussian.Request
variable {ι β : Type} [Fintype ι] {d : ℕ} {m : Filter β}
  {Q : β → Gaussian.Request ι d} {y : ι → ℝ} {C : ℝ}

def reflect (Q : Request ι d) : Request ι d :=
  { Q with place := conj Q.place, target := star Q.target }

omit [Fintype ι] in
lemma reflect_taylor (Q : Request ι d) : Q.reflect.taylor = star Q.taylor := by
  funext j
  change _ = conj (Q.taylor j)
  simp only [taylor,reflect,conj_im,map_add,conj_ofReal,map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  simp only [TrialSegment.divided,real_smul,map_mul,conj_ofReal,map_pow,conj_I]
  simp only [ofReal_div,ofReal_pow,ofReal_neg]
  rw [neg_pow,neg_pow Complex.I]
  ring

lemma reflect_close (Q : Request ι d) : Q.reflect.close C ↔ Q.close C := by
  rw [close,reflect_taylor]
  change ‖star Q.target - star Q.taylor‖ ≤ C * |-Q.place.im|^(d+3) ↔ _
  rw [← star_sub,norm_star,abs_neg];rfl

theorem Receding.reflect (h : Receding Q y C m) : Receding (Request.reflect ∘ Q) y C m := by
  have ht := h.height.neg
  rw [neg_zero] at ht
  exact ⟨h.value,h.jets,ht,h.accurate.mono fun _ u => (reflect_close _).mpr u⟩

end Gaussian.Request
namespace Layout.TargetFamily
open Gaussian Transfer
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P : L.TargetFamily m B (Y:=ι→ℂ)} {Q : β → Gaussian.Request ι d} {y : ι → ℝ}

def reflect (P : L.TargetFamily m B (Y:=ι→ℂ)) : L.TargetFamily m B (Y:=ι→ℂ) :=
  ⟨P.anchor,conj ∘ P.place,P.far,P.lower,
    fun x j z => if z.im=0 then P.background x j z else conj (P.background x j (conj z)),star ∘ P.ord⟩

omit [Fintype ι] in
lemma reflect_real (x : β) (j : Fin (n+1)) (t : ℝ) :
    P.reflect.background x j t = P.background x j t := by simp [reflect]

omit [Fintype ι] in
lemma reflect_rate (x : β) (j : Fin (n+1)) (t : ℝ) :
    L.rate (P.anchor x) (P.reflect.background x) j t = L.rate (P.anchor x) (P.background x) j t := by
  have he : L.realPath (P.anchor x) (P.reflect.background x) j = L.realPath (P.anchor x) (P.background x) j :=
    funext fun u => congrArg re (L.path_eq_at (fun j _ => reflect_real x j u) j)
  simp only [rate,he]

variable (h : P.TargetJets bg Q) (ht : Request.Receding Q y C m)
  (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
include h ht hs

theorem TargetJets.mirrorMatch :
    ∀ᶠ x in m,L.MirrorMatch (P.anchor x) (P.background x) (P.reflect.background x) (P.place x) := by
  filter_upwards [h.reach,((analytic_lift y).continuousAt.tendsto.comp ht.value).eventually hs] with x hr hs
  refine ⟨fun j hj => ?_,fun j => reflect_rate x j _⟩
  by_cases hz : (P.place x).im = 0
  · have hu : P.place x = ((P.place x).re:ℂ) := Complex.ext rfl hz
    rw [hu,conj_ofReal,reflect_real,← hr.center j hj]
    have he : star (lift (Q x).center) = lift (Q x).center := funext fun i => conj_ofReal _
    specialize hs j hj
    simp only [comp_apply,he] at hs;exact hs
  simp [TargetFamily.reflect,hz]

theorem TargetJets.reflect : P.reflect.TargetJets bg (Request.reflect ∘ Q) := by
  refine ⟨h.pos,h.place.mono (fun _ u => congrArg conj u),h.target.mono (fun _ u => congrArg star u),?_⟩
  filter_upwards [h.reach,h.mirrorMatch ht hs,(ht.target_limit.congr' h.target).eventually hs] with x hx hr hs
  refine ⟨fun j hj => ?_,fun j hj => (hx.center j hj).trans (reflect_real x j _).symm,fun j hj => ?_⟩
  · exact (hs j hj).trans ((congrArg conj (hx.target j hj)).trans (hr.reflected j hj).symm)
  simp only [reflect_real]
  exact hx.speed j hj

end Layout.TargetFamily
end Hilbert16.Flags
