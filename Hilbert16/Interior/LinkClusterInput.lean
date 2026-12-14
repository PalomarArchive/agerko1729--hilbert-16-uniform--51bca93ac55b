module

public import Hilbert16.Interior.LinkDual

@[expose] public section

/-! # A fixed analytic Taylor budget independent of the limiting slope -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Dual
open Transfer Transfer.Cluster
variable {I Q Y : Type} [Fintype I] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (D : RealForm Q Y)

abbrev RealKey (Q I : Type) := Q × (I → ℝ) × ℝ
abbrev ComplexKey (Y I : Type) := Y × (I → ℂ) × ℂ

def form (I : Type) [Fintype I] : RealForm (RealKey Q I) (ComplexKey Y I) :=
  D.prod ((RealForm.scalar.pi _).prod RealForm.scalar)

variable (R : RealKey Q I → ℝ) (p : Q)

def unpack (x : ComplexKey Y I × (Option I → ℂ)) : ComplexKey Y I :=
  (x.1.1,x.2 ∘ some,x.2 none)

def carrier := (form D I).extension R ∘ unpack

def center : ComplexKey Y I := (D.toC p,0,0)

abbrev Taylor := Flags.Generated.WordExpansion (center D (I := I) p) (carrier D R)

theorem taylor [FiniteDimensional ℝ Q] (h : AnalyticAt ℝ R (p,0,0)) : Nonempty (Taylor D R p) := by
  classical
  apply Flags.Generated.exists_wordExpansion
  let y : ComplexKey Y I × (Option I → ℂ) := (center D p,0)
  have hi (i) : AnalyticAt ℂ (fun w : ComplexKey Y I × (Option I → ℂ) => w.2 i) y :=
    analyticAt_pi_iff.mp analyticAt_snd i
  have ha : AnalyticAt ℂ unpack y :=
    (analyticAt_fst.comp analyticAt_fst).prod ((AnalyticAt.pi fun i => hi (some i)).prod (hi none))
  refine ((form D I).extended h).1.comp_of_eq ha ?_
  change (D.toC p,0,0) = (D.toC p,(RealForm.scalar.pi I).toC 0,RealForm.scalar.toC 0)
  simp

variable {D R p} (T : Taylor D R p) (P : Profile I) {A : ℝ} (hA : 0 < A)

def scale := T.span / Real.exp 3
theorem scale_pos : 0 < scale T := div_pos T.span_pos (Real.exp_pos _)
theorem scale_small : scale T*Real.exp 2 < T.span := by
  rw [scale,div_mul_eq_mul_div,div_lt_iff₀ (Real.exp_pos _)]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) T.span_pos

def amplitudes (y : ComplexKey Y I) : Option I → ℂ
  | none => scale T
  | some i => y.2.1 i

def input (d : ℝ) : Input (letters P d) (active P) (center D p) (carrier D R) where
  T := T
  A := A
  M := margin A
  D := (scale T:ℂ)⁻¹
  pos := hA
  large := le_rfl
  g := amplitudes T
  u y := y.2.2/(scale T:ℂ)
  hu := (analyticAt_snd.comp analyticAt_snd).div analyticAt_const (by exact_mod_cast (scale_pos T).ne')
  u₀ := by simp [center]
  hg := by
    rintro (_|i)
    · exact analyticAt_const
    exact analyticAt_pi_iff.mp (analyticAt_fst.comp analyticAt_snd) i
  g₀ := by
    rintro (_|i)
    · simpa [amplitudes,letters,degree,abs_of_pos (scale_pos T)] using scale_small T
    simpa [amplitudes,center] using T.span_pos
  fast := by rintro _ ⟨i,_,rfl⟩; rfl

theorem domain_eq (d : ℝ) : (input T P hA d).domain = (input T P hA 0).domain := by
  unfold Input.domain
  congr 1
  ext y
  exact ⟨fun h => ⟨h.mem,h.hu,h.small,h.hg,h.amp,h.fast⟩,fun h => ⟨h.mem,h.hu,h.small,h.hg,h.amp,h.fast⟩⟩

theorem admitted {d : ℝ} (h : Principal P d A) :
    ∃ R, (input T P hA d).family.Admits R := by
  obtain ⟨S,hS⟩ := h.rates hA
  refine ⟨S,(input T P hA d).admits hS ?_⟩
  have hh := fast P h.margin d
  rw [sub_self,Complex.ofReal_zero] at hh
  exact hh

end Hilbert16.Interior.Links.Dual
