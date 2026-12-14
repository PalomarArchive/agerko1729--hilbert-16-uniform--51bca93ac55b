module

public import Hilbert16.Jet
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-!
# Clearing denominators (§3.6)

A vector of functions has one scalar denominator. Its numerator
and denominator are finite polynomials in independent jets. The
identity holds on the open domain and requires no extension of the
reciprocal to the boundary.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16

variable {E Z A B C T N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

def RationalJet (h : E → Z) (π : A →L[ℝ] E) (S : Set A) (f : A → B) : Prop :=
  ∃ (a : A → B) (b : A → ℝ), JetPoly h π a ∧ JetPoly h π b ∧
    ∀ z ∈ S, b z ≠ 0 ∧ b z • f z = a z

variable {h : E → Z} {π : A →L[ℝ] E} {S : Set A} {f : A → B}

theorem JetPoly.rational (hf : JetPoly h π f) : RationalJet h π S f :=
  ⟨f, fun _ => 1, hf, .const _, fun _ _ => ⟨one_ne_zero, one_smul _ _⟩⟩

namespace RationalJet

theorem mono (hf : RationalJet h π S f) {S' : Set A} (hsub : S' ⊆ S) :
    RationalJet h π S' f := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  exact ⟨a,b,ha,hb,fun z hz => he z (hsub hz)⟩

theorem pull (hf : RationalJet h π S f) (u : N →L[ℝ] A) :
    RationalJet h (π.comp u) (u ⁻¹' S) (f ∘ u) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  exact ⟨a ∘ u, b ∘ u, ha.pull u, hb.pull u, fun z hz => he (u z) hz⟩

theorem linear (v : B →L[ℝ] C) (hf : RationalJet h π S f) :
    RationalJet h π S (fun z => v (f z)) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  refine ⟨_, b, JetPoly.linear v ha, hb, fun z hz => ⟨(he z hz).1, ?_⟩⟩
  rw [← map_smul, (he z hz).2]

theorem bilin (v : B →L[ℝ] C →L[ℝ] T) {g : A → C}
    (hf : RationalJet h π S f) (hg : RationalJet h π S g) :
    RationalJet h π S (fun z => v (f z) (g z)) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  obtain ⟨c,d,hc,hd,hg⟩ := hg
  refine ⟨_, _, JetPoly.bilin v ha hc, hb.mul hd, fun z hz =>
    ⟨mul_ne_zero (he z hz).1 (hg z hz).1, ?_⟩⟩
  change (b z * d z) • v (f z) (g z) = v (a z) (c z)
  rw [← (he z hz).2, ← (hg z hz).2, map_smul v, smul_apply, map_smul, smul_smul]

theorem add {g : A → B} (hf : RationalJet h π S f) (hg : RationalJet h π S g) :
    RationalJet h π S (fun z => f z + g z) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  obtain ⟨c,d,hc,hd,hg⟩ := hg
  refine ⟨_, _, (hd.smul ha).add (hb.smul hc), hb.mul hd, fun z hz =>
    ⟨mul_ne_zero (he z hz).1 (hg z hz).1, ?_⟩⟩
  change (b z * d z) • (f z + g z) = d z • a z + b z • c z
  rw [← (he z hz).2, ← (hg z hz).2, smul_add, smul_smul, smul_smul, mul_comm (d z)]

theorem neg (hf : RationalJet h π S f) : RationalJet h π S (fun z => -f z) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  exact ⟨_, b, ha.neg, hb, fun z hz => ⟨(he z hz).1, by simp [smul_neg, (he z hz).2]⟩⟩

theorem sub {g : A → B} (hf : RationalJet h π S f) (hg : RationalJet h π S g) :
    RationalJet h π S (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pair {g : A → C} (hf : RationalJet h π S f) (hg : RationalJet h π S g) :
    RationalJet h π S (fun z => (f z,g z)) := by
  simpa using (linear (ContinuousLinearMap.inl ℝ B C) hf).add
    (linear (ContinuousLinearMap.inr ℝ B C) hg)

theorem inv {g : A → ℝ} (hg : RationalJet h π S g) (hn : ∀ z ∈ S, g z ≠ 0) :
    RationalJet h π S (fun z => (g z)⁻¹) := by
  obtain ⟨a,b,ha,hb,he⟩ := hg
  refine ⟨b, a, hb, ha, fun z hz => ?_⟩
  rw [← (he z hz).2]
  exact ⟨mul_ne_zero (he z hz).1 (hn z hz), by simp [smul_eq_mul, hn z hz]⟩

theorem diff {U : Set E} (hh : AnalyticOnNhd ℝ h U) (ho : IsOpen S) (hs : MapsTo π S U)
    (hf : RationalJet h π S f) (hf' : ∀ z ∈ S, DifferentiableAt ℝ f z) :
    RationalJet h π S (fderiv ℝ f) := by
  obtain ⟨a,b,ha,hb,he⟩ := hf
  obtain ⟨da,hda,dha⟩ := ha.derivative hh
  obtain ⟨db,hdb,dhb⟩ := hb.derivative hh
  refine ⟨_, _, (hb.smul hda).sub (JetPoly.bilin (ContinuousLinearMap.smulRightL ℝ A B) hdb ha),
    hb.mul hb, fun z hz => ⟨mul_ne_zero (he z hz).1 (he z hz).1, ?_⟩⟩
  have heq : a =ᶠ[𝓝 z] fun w => b w • f w :=
    (ho.eventually_mem hz).mono fun w hw => (he w hw).2.symm
  have hder := (dha z (hs hz)).unique
    (((dhb z (hs hz)).fun_smul (hf' z hz).hasFDerivAt).congr_of_eventuallyEq heq)
  change (b z * b z) • fderiv ℝ f z = b z • da z - (db z).smulRight (a z)
  rw [hder, smul_add, smul_smul, ← (he z hz).2]
  have hsr : (db z).smulRight (b z • f z) = b z • (db z).smulRight (f z) := by
    ext x
    exact smul_comm _ _ _
  rw [hsr, add_sub_cancel_right]

theorem clear (hf : RationalJet h π S f) :
    ∃ a : A → B, JetPoly h π a ∧ ∀ z ∈ S, f z = 0 ↔ a z = 0 := by
  obtain ⟨a,b,ha,_,he⟩ := hf
  exact ⟨a, ha, fun z hz => by rw [← (he z hz).2, smul_eq_zero, or_iff_right (he z hz).1]⟩

end RationalJet
end Hilbert16
