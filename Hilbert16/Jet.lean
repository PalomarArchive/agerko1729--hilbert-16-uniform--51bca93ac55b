module

public import Hilbert16.Datum
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

/-!
# Independent jets (§3.6)

A single vector h collects the basic functions on E. A jet is formed
*before* the argument projection π. A polynomial in jets is a finite
expression using the independent coordinates, constants, linear and
bilinear maps, and values of the jets. Differentiation and division
are absent from the polynomial operations.
-/

noncomputable section
open Set Function

namespace Hilbert16

variable {E Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

inductive Jet (h : E → Z) : {B : Type} → [NormedAddCommGroup B] → [NormedSpace ℝ B] →
    [FiniteDimensional ℝ B] → (E → B) → Prop where
  | base : Jet h h
  | next {B : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {f : E → B} (hf : Jet h f) : Jet h (fderiv ℝ f)

variable {A : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

inductive JetPoly (h : E → Z) (π : A →L[ℝ] E) :
    {B : Type} → [NormedAddCommGroup B] → [NormedSpace ℝ B] → [FiniteDimensional ℝ B] →
    (A → B) → Prop where
  | leaf {B : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {f : E → B} (hf : Jet h f) : JetPoly h π (fun z => f (π z))
  | const {B : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      (b : B) : JetPoly h π (fun _ => b)
  | var : JetPoly h π id
  | add {B : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      {f g : A → B} (hf : JetPoly h π f) (hg : JetPoly h π g) :
      JetPoly h π (fun z => f z + g z)
  | linear {B C : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      (u : B →L[ℝ] C) {f : A → B} (hf : JetPoly h π f) : JetPoly h π (fun z => u (f z))
  | bilin {B C T : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
      [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      (u : B →L[ℝ] C →L[ℝ] T) {f : A → B} {g : A → C}
      (hf : JetPoly h π f) (hg : JetPoly h π g) : JetPoly h π (fun z => u (f z) (g z))

variable {B C T N : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

variable {h : E → Z} {π : A →L[ℝ] E} {U : Set E}

theorem Jet.analytic {f : E → B} (hf : Jet h f) (hh : AnalyticOnNhd ℝ h U) :
    AnalyticOnNhd ℝ f U := by
  induction hf with
  | base => exact hh
  | next _ ih => exact fun x hx => (ih x hx).fderiv

namespace JetPoly

theorem analytic {f : A → B} (hf : JetPoly h π f) (hh : AnalyticOnNhd ℝ h U) :
    AnalyticOnNhd ℝ f (π ⁻¹' U) := by
  induction hf with
  | leaf hj => exact fun x hx => (hj.analytic hh _ hx).comp (π.analyticAt x)
  | const _ => exact fun _ _ => analyticAt_const
  | var => exact fun _ _ => analyticAt_id
  | add _ _ hf hg => exact fun x hx => (hf x hx).add (hg x hx)
  | linear u _ hf => exact fun x hx => (u.analyticAt _).comp (hf x hx)
  | bilin u _ _ hf hg => exact fun x hx => analytic_bilin u (hf x hx) (hg x hx)

theorem pull {f : A → B} (hf : JetPoly h π f) (u : N →L[ℝ] A) :
    JetPoly h (π.comp u) (fun z => f (u z)) := by
  induction hf with
  | leaf hj => exact leaf hj
  | const b => exact const b
  | var => exact linear u var
  | add _ _ hf hg => exact hf.add hg
  | linear v _ hf => exact linear v hf
  | bilin v _ _ hf hg => exact bilin v hf hg

theorem smul {b : A → ℝ} {f : A → B} (hb : JetPoly h π b) (hf : JetPoly h π f) :
    JetPoly h π (fun z => b z • f z) :=
  bilin (ContinuousLinearMap.lsmul ℝ ℝ) hb hf

theorem mul {f g : A → ℝ} (hf : JetPoly h π f) (hg : JetPoly h π g) :
    JetPoly h π (fun z => f z * g z) := hf.smul hg

theorem neg {f : A → B} (hf : JetPoly h π f) : JetPoly h π (fun z => -f z) := by
  simpa only [neg_one_smul] using (const (-1 : ℝ)).smul hf

theorem sub {f g : A → B} (hf : JetPoly h π f) (hg : JetPoly h π g) :
    JetPoly h π (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pair {f : A → B} {g : A → C} (hf : JetPoly h π f) (hg : JetPoly h π g) :
    JetPoly h π (fun z => (f z, g z)) := by
  simpa using (linear (ContinuousLinearMap.inl ℝ B C) hf).add
    (linear (ContinuousLinearMap.inr ℝ B C) hg)

theorem clmComp {f : A → C →L[ℝ] T} {g : A → B →L[ℝ] C}
    (hf : JetPoly h π f) (hg : JetPoly h π g) :
    JetPoly h π (fun z => (f z).comp (g z)) :=
  bilin (ContinuousLinearMap.compL ℝ B C T) hf hg

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ C]
  [FiniteDimensional ℝ T] in
private theorem d_bilin (u : B →L[ℝ] C →L[ℝ] T) {f : A → B} {g : A → C}
    {df : A →L[ℝ] B} {dg : A →L[ℝ] C} {x : A}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) :
    HasFDerivAt (fun z => u (f z) (g z))
      ((u (f x)).comp dg + (u.flip (g x)).comp df) x :=
  ((u.hasFDerivAt.comp x hf).clm_apply hg)

/-- The chain and product rules move every derivative to the leaves.
The new expression uses only finitely many additional jets. -/
theorem derivative {f : A → B} (hf : JetPoly h π f) (hh : AnalyticOnNhd ℝ h U) :
    ∃ df : A → (A →L[ℝ] B), JetPoly h π df ∧
      ∀ z, π z ∈ U → HasFDerivAt f (df z) z := by
  induction hf with
  | leaf hj =>
    exact ⟨_, (leaf hj.next).clmComp (const π), fun z hz =>
      (hj.analytic hh _ hz).differentiableAt.hasFDerivAt.comp z π.hasFDerivAt⟩
  | const b => exact ⟨_, const 0, fun z _ => hasFDerivAt_const b z⟩
  | var => exact ⟨_, const (ContinuousLinearMap.id ℝ A), fun z _ => hasFDerivAt_id z⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨df, hf, hdf⟩ := ih1
    obtain ⟨dg, hg, hdg⟩ := ih2
    exact ⟨_, hf.add hg, fun z hz => (hdf z hz).add (hdg z hz)⟩
  | linear u _ ih =>
    obtain ⟨df, hf, hdf⟩ := ih
    exact ⟨_, (const u).clmComp hf, fun z hz => u.hasFDerivAt.comp z (hdf z hz)⟩
  | bilin u hf hg ih1 ih2 =>
    obtain ⟨df, hf', hdf⟩ := ih1
    obtain ⟨dg, hg', hdg⟩ := ih2
    exact ⟨_, ((linear u hf).clmComp hg').add ((linear u.flip hg).clmComp hf'),
      fun z hz => d_bilin u (hdf z hz) (hdg z hz)⟩

end JetPoly
end Hilbert16
