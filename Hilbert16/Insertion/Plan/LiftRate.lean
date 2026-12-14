module

public import Hilbert16.Insertion.Plan.Terminal
public import Hilbert16.Insertion.First.Shadow

@[expose] public section

/-! All-order negligible jets have arbitrary exponential rates on the floor clock. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ} {L : Floor l}
  {V E V' E' : Type} [NormedAddCommGroup V] [NormedAddCommGroup E]
  [NormedAddCommGroup V'] [NormedAddCommGroup E']
  {x y z : ι → V × E} {r : Filter V} {a : E}
variable [NormedSpace ℝ V] [NormedSpace ℝ E] [NormedSpace ℝ V']
    {p : ι → V} {q : κ → V} {τ : κ → ι} {f : V → E} {j : ℕ}

omit [NormedSpace ℝ E] in
theorem vanishing_rate {g : ι → E} (h : L.Negligible g) (e : ℝ) : Implicit.Rate l (clock L) e g := by
  intro a ha
  obtain ⟨n,hn⟩ := exists_nat_gt a
  filter_upwards [h n,Reexpansion.weight L n,(time L).eventually_ge_atTop 0] with i hi hw hv
  rw [← hw] at hi
  exact hi.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hn.le) hv))

theorem Vanishes.rate (h : Vanishes L p j f) (ht : Tendsto τ k l) (he : q =ᶠ[k] p ∘ τ) (e : ℝ) :
    JetRate k (clock (L.pull ht)) q 0 j e f := by
  have hh : Implicit.Rate k (clock (L.pull ht)) e (f ∘ q) :=
    vanishing_rate ((h.small.pull ht).congr (he.symm.fun_comp f)) e
  induction j generalizing E with
  | zero => exact hh
  | succ j ih =>
    refine ⟨hh,?_,?_⟩
    · filter_upwards [ht.eventually h.2.1,he] with i hi he
      rw [he]; exact hi
    rw [sub_zero]
    exact ih h.derivative (vanishing_rate ((h.derivative.small.pull ht).congr (he.symm.fun_comp (fderiv ℝ f))) e)

theorem rate_pre {U : ι → ℝ} (hu : Tendsto U l atTop) {z : ι → V'} (T : V' →L[ℝ] V) {e : ℝ}
    (he : 0 ≤ e) (h : JetRate l U (T ∘ z) 0 j e f) : JetRate l U z 0 j e (f ∘ T) := by
  have ha : Implicit.Jets l U e z z j (f ∘ T) (fun _ => 0) :=
    jets_affine hu (h.jets he) T (fun _ => T.hasFDerivAt)
  exact (JetGap.compared ha).symm.transfer hu le_rfl JetRate.zero (JetRate.of_jets ha)

end Hilbert16.Insertion
