module

public import Hilbert16.Flags.Segment.RealPhase
public import Hilbert16.Flags.Segment.FreeCurve
public import Hilbert16.Flags.Segment.WeightRegular
public import Hilbert16.Flags.BandComposition

@[expose] public section

/-! All phases up to the current scale are regular on the
master zone, by the triangular exponential recurrence. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

open Expansion
variable [m.NeBot] {j : Fin (n+1)}

omit [Fintype ι] [m.NeBot] in
lemma Tracks.unit (ht : T.Tracks i g) (hj : j ≤ i) :
    ∀ᶠ x in ℛ,‖coord j (g x) - T.Z j x‖ ≤ 1 := by
  have hu := (ht _ hj).norm
  rw [norm_zero] at hu
  exact hu.eventually_le_const one_pos

omit [Fintype ι] in
lemma Tracks.scaleGrowth (ht : T.Tracks i g) (hA : 0 < A) (hj : j ≤ i) :
    T.Growth i 0 (T.zone i) (coord j ∘ g) := by
  have hb : T.Growth i 0 (T.zone i) (T.Z j) := by
    refine ⟨1+1/A,by positivity,0,le_rfl,?_⟩
    filter_upwards [T.re_buffer hA hj 0,(T.log_small j 0 one_pos).filter_mono (T.zone_le hj 0)] with x hx hh
    rw [add_zero,Z,TestPath.Z,Complex.norm_exp,Real.exp_le_exp]
    rw [one_mul] at hh
    exact hh.trans ((le_abs_self _).trans hx)
  have he : T.Growth i 0 (T.zone i) (coord j ∘ g - T.Z j) := Growth.one (ht.unit hj)
  simpa only [sub_add_cancel] using he.add hb ((T.re_large i 0).eventually_ge_atTop 0)

variable [l.NeBot] (h : T.Restores bg i g) (hm : T.MasterTrial y bg i g) (hc : L.FreezeContext M y bg)
include h hm hc

omit [l.NeBot] in
lemma Restores.background (hj : L.dep j) :
    T.Regular i 0 (T.zone i) (bg j ∘ Prod.snd ∘ g) := by
  obtain ⟨K,hK,hy,hg⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (hc.analytic j hj).eventually_analyticAt)
  have hu (k : ι) : T.Regular i 0 (T.zone i) (fun x => (g x).2 k) := by
    refine ⟨h.smooth k,?_,h.defect k⟩
    exact Growth.bounded ((((continuous_apply k).tendsto _).comp hm.center).norm.eventually_le_const (lt_add_one _))
  exact Regular.compose hu hK (hm.center (mem_interior_iff_mem_nhds.mp hy)) (hg.trans interior_subset)

theorem Restores.scale_regular (ht : T.Tracks i g) (hA : 0 < A) (hj : j ≤ i) :
    T.Regular i 0 (T.zone i) (coord j ∘ g) := by
  classical
  have hy := (T.re_large i 0).eventually_ge_atTop 0
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hb := ht.scaleGrowth hA hj
    by_cases hd : L.dep j
    · let X := fun k => (fun _ : β × ℂ => (L.coeff j k:ℂ))*(coord k ∘ g)
      have hx (k) : T.Regular i 0 (T.zone i) (X k) := by
        by_cases he : L.coeff j k = 0
        · rw [show X k = 0 by ext;simp [X,he]]
          exact .zero
        have hu := (L.coeff_le_child he).trans_lt (L.child_lt hd)
        exact (Regular.const _).mul (ih k hu (hu.le.trans hj))
      let Q := ∑ k,X k
      let P := Q + (bg j ∘ Prod.snd ∘ g)
      have hr : T.Regular i 0 (T.zone i) P :=
        (Regular.sum (fun k _ => hx k) hy).add (h.background hm hc hd) hy
      have he : ∀ᶠ x in ℛ,sectionAt x.1 (coord j ∘ g) =ᶠ[𝓝 x.2] sectionAt x.1 (Complex.exp ∘ P) := by
        filter_upwards [h.independent] with x hy
        filter_upwards [hy.2] with z hz
        simp only [sectionAt,comp_apply,P,Q,X,Pi.add_apply,Pi.mul_apply,Finset.sum_apply]
        exact hz.1 _ hd
      have hg : T.Growth i 0 (T.zone i) (Complex.exp ∘ P) := by
        obtain ⟨C,hC,K,hK,hb⟩ := hb
        exact ⟨C,hC,K,hK,(he.and hb).mono fun _ h => (congrArg norm h.1.eq_of_nhds.symm).le.trans h.2⟩
      exact (hr.cexp hg).germs he
    apply Regular.of_hol _ hb
    filter_upwards [h.expression,hm.free_log hc hj hd] with x hx ha
    refine ha.cexp.congr ?_
    filter_upwards [hx] with z hz
    change Complex.exp _ = coord j (g (x.1,z))
    rw [hz]
    exact congrArg Complex.exp (L.free_path_independent _ _ _ _ hd)

end Hilbert16.Flags.Layout.Moving



