module

public import Hilbert16.Flags.JetGrade
public import Hilbert16.Flags.Frozen
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# The exponential character and the jet filtration on germs

Identities of the coefficient functions need hold only locally
at all sufficiently late points. The coefficient ring can use
germs on this filter of neighborhoods.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Flags.JetRate
open Implicit Exponent
variable {ι : Type*} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {l : Filter ι} {U : ι → ℝ} {x : ι → X} {k : ℕ} {a ε : ℝ}

theorem exp {f : X → ℂ} (hU : Tendsto U l atTop) (hf : JetRate l U x 0 k 0 f)
    (hv : Rate l U a (fun i => Complex.exp (f (x i)))) :
    JetRate l U x 0 k a (fun z => Complex.exp (f z)) := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    have h₁ := ih hf.lower
    have h₂ := h₁.bilin hf.2.2 hU (ContinuousLinearMap.lsmul ℝ ℂ)
    rw [sub_zero,add_zero] at h₂
    apply construct hv (df := fun z => Complex.exp (f z) • fderiv ℝ f z)
    · exact hf.2.1.mono fun _ hi => hi.mono fun _ hz => hz.hasFDerivAt.cexp
    · rw [sub_zero]
      exact h₂

def character (Z : X → ℂ) : Multiplicative (Exponent 1) →* (X → ℂ) where
  toFun a z := Complex.exp (-(head a.toAdd : ℂ) * Z z)
  map_one' := by ext z; simp
  map_mul' a b := by
    ext z
    change Complex.exp (-(head (a.toAdd+b.toAdd) : ℂ) * Z z) = _
    simp [add_mul,Complex.exp_add]
    exact mul_comm _ _

theorem character_bound (hU : Tendsto U l atTop) {Z : X → ℂ}
    (hz : JetRate l U x 0 k 0 Z) (he : ∀ᶠ i in l, (Z (x i)).re = U i) (e : Exponent 1) :
    JetRate l U x 0 k (head e) (character Z (.ofAdd e)) := by
  let c := -(head e : ℂ)
  have hf : JetRate l U x 0 k 0 (fun z => c * Z z) :=
    hz.linear hU (ContinuousLinearMap.mul ℝ ℂ c)
  apply exp hU hf
  intro d hd
  filter_upwards [he,hU.eventually (eventually_ge_atTop 0)] with i hi hpos
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [c,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero,hi]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hd.le) hpos

def tubes (l : Filter ι) (x : ι → X) : Filter X := l.bind fun i => 𝓝 (x i)
abbrev BandGerm (l : Filter ι) (x : ι → X) := Germ (tubes l x) ℂ

def toBand (l : Filter ι) (x : ι → X) : (X → ℂ) →+* BandGerm l x :=
  Germ.coeRingHom (tubes l x)

omit [NormedSpace ℝ X] in
theorem toBand_eq {f g : X → ℂ} : toBand l x f = toBand l x g ↔ NearEq l x f g :=
  Germ.coe_eq.trans eventually_bind

def bandGrade (hU : Tendsto U l atTop) (x : ι → X) (ε : ℝ) (k : ℕ) : Grade (BandGerm l x) where
  holds a g := ∃ f, toBand l x f = g ∧ JetRate l U x ε k a f
  weaken := by rintro a b g ⟨f,rfl,hf⟩ hb; exact ⟨f,rfl,hf.weaken hb⟩
  zero a := ⟨0,map_zero _,zero⟩
  one := ⟨1,map_one _,const hU 1⟩
  add := by
    rintro a _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f+g,map_add _ _ _,hf.add hg hU⟩
  neg := by
    rintro a _ ⟨f,rfl,hf⟩
    exact ⟨-f,map_neg _ _,hf.neg hU⟩
  mul := by
    rintro a b _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f*g,map_mul _ _ _,hf.bilin hg hU (ContinuousLinearMap.mul ℝ ℂ)⟩

theorem bandGrade_iff (hU : Tendsto U l atTop) {f : X → ℂ} :
    (bandGrade hU x ε k).holds a (toBand l x f) ↔ JetRate l U x ε k a f := by
  constructor
  · rintro ⟨g,he,hg⟩
    exact hg.congr (toBand_eq.mp he)
  · exact fun h => ⟨f,rfl,h⟩

theorem charge_band (hU : Tendsto U l atTop) {g : BandGerm l x}
    (h : (bandGrade hU x 0 k).holds a g) (he : 0 ≤ ε) :
    (bandGrade hU x ε k).holds a g := by
  obtain ⟨f,rfl,hf⟩ := h
  exact ⟨f,rfl,hf.charge he⟩

def frozen (l : Filter ι) (x : ι → X) (Z : X → ℂ) :
    Multiplicative (Exponent 1) →* BandGerm l x :=
  (toBand l x).toMonoidHom.comp (character Z)

theorem frozen_bound (hU : Tendsto U l atTop) {Z : X → ℂ}
    (hz : JetRate l U x 0 k 0 Z) (he : ∀ᶠ i in l, (Z (x i)).re = U i) (e : Exponent 1) :
    (bandGrade hU x 0 k).holds (head e) (frozen l x Z (.ofAdd e)) :=
  ⟨_,rfl,character_bound hU hz he e⟩

end Hilbert16.Flags.JetRate
