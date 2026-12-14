module

public import Hilbert16.Flags.ResponsePartial
public import Hilbert16.Flags.IndexedJets

@[expose] public section

/-! The derivative recursion at a common point exactly
controls the real jet of the difference of two functions. -/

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

structure Twin (D : Budget l) (n : ℕ) (x : ι → X) (f q : ι → X → Y) : Prop where
  live : Orders l D.U 0 n x f
  frozen : Orders l D.U 0 n x q
  gap : Orders l D.U D.a n x (f-q)

theorem Twin.value (h : Twin D n x f q) : Compared l D.U D.a (read f x) (read q x) :=
  ⟨h.live.value,h.frozen.value,h.gap.value⟩

theorem Twin.deriv (h : Twin D (n+1) x f q) : Twin D n x (derivative f) (derivative q) :=
  ⟨h.live.deriv,h.frozen.deriv,h.gap.deriv.congr (difference_deriv (near_smooth h.live.smooth)
    (near_smooth h.frozen.smooth))⟩

theorem Twin.jets (h : Twin D n x f q) : Indexed.Jets D x x n f q := by
  induction n generalizing Y with
  | zero => exact h.value
  | succ n ih => exact ⟨h.value,near_smooth h.live.smooth,near_smooth h.frozen.smooth,ih h.deriv⟩

theorem Twin.of_jets (hf : ∀ᶠ i in l,ContDiffAt ℝ n (f i) (x i))
    (hq : ∀ᶠ i in l,ContDiffAt ℝ n (q i) (x i)) (h : Indexed.Jets D x x n f q) :
    Twin D n x f q := by
  induction n generalizing Y with
  | zero =>
    exact ⟨Orders.first hf h.value.left (by omega),Orders.first hq h.value.right (by omega),
      Orders.first ((hf.and hq).mono fun _ he => he.1.sub he.2) h.value.diff (by omega)⟩
  | succ n ih =>
    have hr : Twin D n x (derivative f) (derivative q) :=
      ih (hf.mono fun _ ht => ht.fderiv_right (by simp)) (hq.mono fun _ ht => ht.fderiv_right (by simp)) h.2.2.2
    have hd := hr.gap.congr ((difference_deriv h.2.1 h.2.2.1).mono fun _ h => h.symm)
    exact ⟨Orders.first hf h.1.left (fun _ he => Nat.succ_inj.mp he ▸ hr.live),
      Orders.first hq h.1.right (fun _ he => Nat.succ_inj.mp he ▸ hr.frozen),
      Orders.first ((hf.and hq).mono fun _ he => he.1.sub he.2) h.1.diff (fun _ he => Nat.succ_inj.mp he ▸ hd)⟩

theorem Twin.of_gap (ha : 0 ≤ D.a) (hf : Orders l D.U 0 n x f) (he : Orders l D.U D.a n x (f-q)) :
    Twin D n x f q := by
  have hg : Orders l D.U 0 n x (f-q) := ⟨he.smooth,fun k hk => (he.bound k hk).weaken ha⟩
  refine ⟨hf,(hf.add D.large (hg.linear D.large (-ContinuousLinearMap.id ℝ Y))).congr ?_,he⟩
  exact .of_forall fun i => .of_forall fun w => by simp


end Hilbert16.Flags.Response
