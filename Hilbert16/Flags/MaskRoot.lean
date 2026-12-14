module

public import Hilbert16.Flags.MaskComposition
public import Hilbert16.Flags.ChosenGerm

@[expose] public section

/-! The real form of implicit selection needs only continuity,
the local equation and a nonsingular Jacobian. All cutoff and
growth estimates survive, in any prescribed finite order. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}

open Reexpansion (compose)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ E]

variable {M : Masks l} [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace X] [CompleteSpace Y]
    {K L : ι → X × Y → Y}

omit [NormedSpace ℂ X] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y] in
theorem smooth_root {p : X} {s : X → Y} {F : X × Y → Y}
    (hF : ContDiffAt ℝ ↑(n+1) F (p,s p)) (hu : IsUnit (ds F (p,s p)))
    (hs : ContinuousAt s p) (he : ∀ᶠ z in 𝓝 p,F (z,s z) = 0) :
    ContDiffAt ℝ ↑(n+1) s p ∧ ∀ᶠ z in 𝓝 p,RegularAt F s z := by
  obtain ⟨w,hw⟩ := hu
  have hi : (ds F (p,s p)).IsInvertible := ⟨ContinuousLinearEquiv.ofUnit w,hw⟩
  have hn : (↑(n+1) : WithTop ℕ∞) ≠ 0 := by simp
  have hc := hF.contDiffAt_implicitFunction hn hi
  have hd : ContDiffAt ℝ ↑(n+1) s p := by
    apply hc.congr_of_eventuallyEq
    filter_upwards [(continuousAt_id.prodMk hs).eventually (hF.eventually_apply_eq_iff_implicitFunction hn hi),he] with t hh ht
    exact (hh.mp (ht.trans he.self_of_nhds.symm)).symm
  have hn' : (1:WithTop ℕ∞) ≤ ↑(n+1) := by exact_mod_cast Nat.succ_pos n
  exact ⟨hd,regular_near (hF.of_le hn') (hd.of_le hn') he ⟨w,hw⟩⟩

theorem Masks.Pair.implicit
    (hK : M.Pair (n+1) (read (Reexpansion.graph f) x) K L)
    (hh : ∀ᶠ i in l,AnalyticAt ℂ (L i) (x i,f i (x i)) ∧ L i (x i,f i (x i)) = 0)
    (hz : ∀ᶠ i in l,ContinuousAt (f i) (x i) ∧ ∀ᶠ z in 𝓝 (x i),K i (z,f i z) = 0)
    (hu : ∀ᶠ i in l,IsUnit (ds (K i) (x i,f i (x i))))
    (he : ExpBound l M.V (fun i => Ring.inverse (ds (K i) (x i,f i (x i)))))
    (hv : ExpBound l M.V (read f x)) : M.Pair (n+1) x f (roots L x f) := by
  have ht : ∀ᶠ i in l,ContDiffAt ℝ ↑(n+1) (f i) (x i) ∧ ∀ᶠ z in 𝓝 (x i),RegularAt (K i) (f i) z := by
    filter_upwards [hu,hz,hK.exp.regular] with i hu hz hk
    exact smooth_root (s := f i) hk hu hz.1 hz.2
  obtain ⟨a,ha,hK⟩ := hK
  have hs : Indexed.Solved (M.budget a) (x ∘ Prod.fst) (K ∘ Prod.fst) (f ∘ Prod.fst) :=
    ⟨M.fst.eventually (ht.mono fun _ h => h.2),M.moderate.mpr he⟩
  refine ⟨a,ha,Twin.chosen (L := L ∘ Prod.fst) ha hs (M.moderate.mpr hv)
    (M.fst.eventually (ht.mono fun _ h => h.1)) (M.fst.eventually hh) hK⟩


end Hilbert16.Flags.Response
