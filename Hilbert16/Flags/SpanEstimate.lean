module

public import Hilbert16.Flags.TrialPolynomial

@[expose] public section

/-! Values of an uncharged row and derivatives of its outer
field can be bounded with one common threshold. -/

noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.DiscEstimate
variable {f g : ℂ → ℂ} {N : ℕ} {z a b : ℂ} {ε δ : ℝ}
lemma TinySpan.add (h : TinySpan f a N ε z) (k : TinySpan g b N δ z) : TinySpan (f+g) (a+b) N (ε+δ) z := by
  have hh (j : ℕ) : iteratedDeriv j (f+g) (z.re:ℂ) = iteratedDeriv j f (z.re:ℂ)+iteratedDeriv j g (z.re:ℂ) :=
    iteratedDeriv_add h.analytic.contDiffAt k.analytic.contDiffAt
  refine ⟨h.analytic.add k.analytic,fun j hj => ?_,?_⟩
  · rw [hh,add_div];exact (norm_add_le _ _).trans (add_le_add (h.coeff _ hj) (k.coeff _ hj))
  have he : poly (f+g) z.re N z = poly f z.re N z + poly g z.re N z := by
    simp only [poly,hh,add_div,mul_add,Finset.sum_add_distrib]
  rw [he,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add h.taylor k.taylor)

lemma poly_sub (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    poly (f-g) a N z = poly f a N z - poly g a N z := by
  have he (j : ℕ) : iteratedDeriv j (f-g) a = iteratedDeriv j f a-iteratedDeriv j g a :=
    iteratedDeriv_sub hf.contDiffAt hg.contDiffAt
  simp only [poly,he,sub_div,mul_sub,Finset.sum_sub_distrib]

end Hilbert16.Flags.DiscEstimate
namespace Hilbert16.Flags.Layout
open Complexify Transfer Gaussian DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d} {D : Tree n (ι → ℂ) (n+1)}
  (h : L.TestedSpans y bg A D) (hg : AnalyticAt ℂ D.centerValue (lift y))
  (hQ : P.TargetJets bg Q) (ht : Request.Receding Q y C m) (hp : 2 ≤ p) (i : Fin (n+1))
local notation "G" => fun x : β => L.onPath bg D.root (P.anchor x) (Gaussian.Request.path (Q x) y 1 0)
local notation "c" => D.centerValue (lift y)
include h hg hQ ht hp

lemma TestedSpans.absolute :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,∀ ε > 0,∀ᶠ x in P.part A p i δ,
      TinySpan ((G) x - fun _ => c) (D.centerRow i (P.point x)-c) N ε (P.place x) := by
  let g := D.centerValue - fun _ => c
  have h₀ : g (lift y) = 0 := sub_self _
  have ha : AnalyticAt ℂ g (lift y) := hg.sub analyticAt_const
  filter_upwards [h P hQ ht hp i] with δ hx N ε he
  have hl : P.part A p i δ ≤ m := inf_le_left
  filter_upwards [hx N _ (half_pos he),(ht.tiny ha h₀ N (half_pos he)).filter_mono hl,hQ.place.filter_mono hl,
    ht.accurate.filter_mono hl,hQ.target.filter_mono hl] with x hx hh hz hu hv
  have he := (Q x).hits y 1 one_ne_zero hu
  rw [hz] at hh he
  have hs := hx.add hh.span
  rw [add_halves,comp_apply,he,hv] at hs
  refine hs.congr (.of_forall fun _ => ?_) ?_ <;> exact sub_add_sub_cancel _ _ _

lemma TestedSpans.derivative :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),Tendsto (fun x => _root_.deriv ((G) x) ((P.place x).re:ℂ)) (P.part A p i δ) (𝓝 0) := by
  filter_upwards [h.absolute hg hQ ht hp i] with δ h
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h 1 _ (half_pos he)] with x hx
  have hh := hx.coeff 1 le_rfl
  rw [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one] at hh
  change ‖_root_.deriv (fun z => (G) x z - c) _‖ ≤ _ at hh
  rw [deriv_sub_const] at hh
  rw [dist_zero_right]
  exact hh.trans_lt (half_lt_self he)

lemma TestedSpans.residual (hc : D.centerValue (lift y) = 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,
      (fun x => D.centerRow i (P.point x)-poly ((G) x) (P.place x).re N (P.place x)) =o[P.part A p i δ] (P.discSize N) := by
  have ha := h.absolute hg hQ ht hp i
  simp only [hc,show (fun _ : ℂ => (0:ℂ)) = 0 from rfl,sub_zero] at ha
  filter_upwards [ha] with δ h N
  refine isLittleO_iff.mpr fun ε he => ?_
  filter_upwards [h N ε he] with x hx
  rw [TargetFamily.discSize,Real.norm_of_nonneg (by positivity)]
  exact hx.taylor

end Hilbert16.Flags.Layout


