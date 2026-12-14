module

public import Mathlib.Topology.Germ
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

/-!
# Ordinary analytic coefficient germs

Equality in the coefficient ring means equality throughout some
neighborhood of the center. Evaluation at the center determines
whether a germ is a unit. It does not determine equality.
-/

noncomputable section
open Filter Topology
namespace Hilbert16.Flags

variable (𝕜 K : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
  [NormedField K] [NormedAlgebra 𝕜 K] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def analyticRing (a : E) : Subring (Germ (𝓝 a) K) where
  carrier := {g | ∃ f : E → K, AnalyticAt 𝕜 f a ∧ (f : Germ (𝓝 a) K) = g}
  zero_mem' := ⟨fun _ => 0,analyticAt_const,rfl⟩
  one_mem' := ⟨fun _ => 1,analyticAt_const,rfl⟩
  add_mem' := by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩; exact ⟨f+g,hf.add hg,rfl⟩
  neg_mem' := by rintro _ ⟨f,hf,rfl⟩; exact ⟨-f,hf.neg,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩; exact ⟨f*g,hf.mul hg,rfl⟩

abbrev AnalyticGerm (a : E) := ↥(analyticRing 𝕜 K a)

namespace AnalyticGerm
variable {𝕜 K} {a : E} {f g : E → K}

def of (f : E → K) (hf : AnalyticAt 𝕜 f a) : AnalyticGerm 𝕜 K a :=
  ⟨f,⟨f,hf,rfl⟩⟩

theorem of_eq (hf : AnalyticAt 𝕜 f a) (hg : AnalyticAt 𝕜 g a) :
    of f hf = of g hg ↔ f =ᶠ[𝓝 a] g := Subtype.ext_iff.trans Germ.coe_eq

theorem of_eq_zero (hf : AnalyticAt 𝕜 f a) : of f hf = 0 ↔ f =ᶠ[𝓝 a] 0 :=
  of_eq hf analyticAt_const

@[simp] theorem of_add (hf : AnalyticAt 𝕜 f a) (hg : AnalyticAt 𝕜 g a) :
    of (f+g) (hf.add hg) = of f hf + of g hg := rfl

@[simp] theorem of_mul (hf : AnalyticAt 𝕜 f a) (hg : AnalyticAt 𝕜 g a) :
    of (f*g) (hf.mul hg) = of f hf * of g hg := rfl

def rep (x : AnalyticGerm 𝕜 K a) : E → K := x.property.choose

theorem analytic (x : AnalyticGerm 𝕜 K a) : AnalyticAt 𝕜 x.rep a := x.property.choose_spec.1

@[simp] theorem of_rep (x : AnalyticGerm 𝕜 K a) : of x.rep x.analytic = x :=
  Subtype.ext x.property.choose_spec.2

theorem rep_of (hf : AnalyticAt 𝕜 f a) : (of f hf).rep =ᶠ[𝓝 a] f :=
  (of_eq _ hf).mp (of_rep _)

def value (a : E) : AnalyticGerm 𝕜 K a →+* K :=
  Germ.valueRingHom.comp (analyticRing 𝕜 K a).subtype

@[simp] theorem value_of (hf : AnalyticAt 𝕜 f a) : value a (of f hf) = f a := rfl

theorem rep_center (x : AnalyticGerm 𝕜 K a) : x.rep a = value a x :=
  congrArg (value a) (of_rep x)

def constant (a : E) : K →+* AnalyticGerm 𝕜 K a where
  toFun c := of (fun _ => c) analyticAt_const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem isUnit_iff (x : AnalyticGerm 𝕜 K a) : IsUnit x ↔ value a x ≠ 0 := by
  constructor
  · exact fun h => (h.map (value a)).ne_zero
  · intro h
    have he : x.rep a ≠ 0 := by rw [rep_center]; exact h
    refine isUnit_iff_exists_inv.mpr ⟨of x.rep⁻¹ (x.analytic.inv he),?_⟩
    have H : x.rep * x.rep⁻¹ =ᶠ[𝓝 a] 1 :=
      (x.analytic.continuousAt.eventually_ne he).mono fun _ hy => mul_inv_cancel₀ hy
    have ht := (of_eq (x.analytic.mul (x.analytic.inv he)) analyticAt_const).mpr H
    rw [of_mul x.analytic (x.analytic.inv he),of_rep] at ht
    exact ht

variable [CompleteSpace K]

theorem analytic_direction (hf : AnalyticAt 𝕜 f a) (v : E) :
    AnalyticAt 𝕜 (fun z => fderiv 𝕜 f z v) a :=
  ((ContinuousLinearMap.apply 𝕜 K v).analyticAt _).comp hf.fderiv

def diff (v : E) (x : AnalyticGerm 𝕜 K a) : AnalyticGerm 𝕜 K a :=
  of (fun z => fderiv 𝕜 x.rep z v) (analytic_direction x.analytic v)

theorem diff_of (v : E) (hf : AnalyticAt 𝕜 f a) :
    diff v (of f hf) = of (fun z => fderiv 𝕜 f z v) (analytic_direction hf v) :=
  (of_eq _ _).mpr (((rep_of hf).fderiv (𝕜 := 𝕜)).mono fun _ hz =>
    congrArg (fun L : E →L[𝕜] K => L v) hz)

@[simp] theorem diff_constant (v : E) (c : K) :
    diff v (constant (𝕜 := 𝕜) a c) = 0 := by
  change diff v (of (fun _ => c) analyticAt_const) = 0
  rw [diff_of,of_eq_zero]
  exact Eventually.of_forall fun _ => by simp

@[simp] theorem diff_zero (v : E) : diff v (0 : AnalyticGerm 𝕜 K a) = 0 :=
  diff_constant v 0

theorem diff_add (v : E) (x y : AnalyticGerm 𝕜 K a) :
    diff v (x+y) = diff v x + diff v y := by
  rw [← of_rep x,← of_rep y,← of_add,diff_of,diff_of,diff_of,← of_add,of_eq]
  filter_upwards [x.analytic.eventually_analyticAt,y.analytic.eventually_analyticAt] with z h₁ h₂
  simp [fderiv_add h₁.differentiableAt h₂.differentiableAt]

theorem diff_mul (v : E) (x y : AnalyticGerm 𝕜 K a) :
    diff v (x*y) = x * diff v y + y * diff v x := by
  rw [← of_rep x,← of_rep y,← of_mul,diff_of,diff_of,diff_of,← of_mul,← of_mul,← of_add,of_eq]
  filter_upwards [x.analytic.eventually_analyticAt,y.analytic.eventually_analyticAt] with z h₁ h₂
  simp [fderiv_mul h₁.differentiableAt h₂.differentiableAt,smul_eq_mul]

def direction (v : E) : AnalyticGerm 𝕜 K a →+ AnalyticGerm 𝕜 K a where
  toFun := diff v
  map_zero' := diff_zero v
  map_add' := diff_add v

end AnalyticGerm
end Hilbert16.Flags
