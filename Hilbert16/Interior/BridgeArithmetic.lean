module

public import Hilbert16.Interior.BridgeComp
public import Hilbert16.SmallSublevels

@[expose] public section

/-! # Arithmetic and finite tuples in the released expression class -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge.Code
variable {X Y Z V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {T : Set Atom} {U : Set X} {f : X → Y} {g : X → Z}

theorem apply (u : Y →L[ℝ] V) (h : Code T U f) : Code T U (fun x => u (f x)) :=
  h.map (linear u)

theorem fst {f : X → Y × Z} (h : Code T U f) : Code T U (fun x => (f x).1) :=
  h.apply (ContinuousLinearMap.fst ℝ _ _)

theorem snd {f : X → Y × Z} (h : Code T U f) : Code T U (fun x => (f x).2) :=
  h.apply (ContinuousLinearMap.snd ℝ _ _)

theorem first {U : Set (X × Y)} : Code T U Prod.fst := var.fst
theorem second {U : Set (X × Y)} : Code T U Prod.snd := var.snd

theorem add {g : X → Y} (hf : Code T U f) (hg : Code T U g) : Code T U (fun x => f x+g x) :=
  (hf.pair hg).apply (ContinuousLinearMap.fst ℝ Y Y + ContinuousLinearMap.snd ℝ Y Y)

theorem sub {g : X → Y} (hf : Code T U f) (hg : Code T U g) : Code T U (fun x => f x-g x) :=
  (hf.pair hg).apply (ContinuousLinearMap.fst ℝ Y Y - ContinuousLinearMap.snd ℝ Y Y)

theorem neg (hf : Code T U f) : Code T U (fun x => -f x) := hf.apply (-ContinuousLinearMap.id ℝ Y)

theorem bilin (u : Y →L[ℝ] Z →L[ℝ] V) (hf : Code T U f) (hg : Code T U g) :
    Code T U (fun x => u (f x) (g x)) :=
  (hf.pair hg).map (g := fun y : Y × Z => u y.1 y.2)
    (polynomial (Poly.bilin u (.linear (ContinuousLinearMap.fst ℝ Y Z) .var)
      (.linear (ContinuousLinearMap.snd ℝ Y Z) .var)))

theorem smul {g : X → ℝ} (hg : Code T U g) (hf : Code T U f) : Code T U (fun x => g x • f x) :=
  hg.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf

theorem mul {f g : X → ℝ} (hf : Code T U f) (hg : Code T U g) : Code T U (fun x => f x*g x) := hf.smul hg

theorem sq {f : X → ℝ} (hf : Code T U f) : Code T U (fun x => f x^2) := by
  simpa only [pow_two] using hf.mul hf

theorem quad (hf : Code T U f) : Code T U (fun x => Domain.quad (f x)) :=
  hf.map (polynomial (Poly.of_jet JetPoly.var.quad))

theorem exp {f : X → ℝ} (hf : Code T U f) : Code T U (fun x => Real.exp (f x)) :=
  hf.map (atom Allowed.exp)

theorem cmul {f g : X → ℂ} (hf : Code T U f) (hg : Code T U g) : Code T U (fun x => f x*g x) :=
  hf.bilin (ContinuousLinearMap.mul ℝ ℂ) hg

variable {ι : Type} {F : ι → X → Y}
theorem sum (s : Finset ι) (hf : ∀ i ∈ s, Code T U (F i)) : Code T U (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (T := T) (U := U) (0:Y))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self ..)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

variable [Fintype ι] {v : X → ι → Y}

theorem proj (hf : Code T U v) (i : ι) : Code T U (fun x => v x i) := hf.apply (ContinuousLinearMap.proj i)

theorem pi (hf : ∀ i, Code T U (fun x => v x i)) : Code T U v := by
  classical
  let L := fun i => ContinuousLinearMap.single ℝ (fun _ : ι => Y) i
  have h := sum Finset.univ (fun i _ => (hf i).apply (L i))
  have he : (fun x => ∑ i, L i (v x i)) = v := by
    ext x i
    simp [L,Finset.sum_apply,Pi.single_apply]
  rw [he] at h
  exact h

end Hilbert16.Interior.Bridge.Code
