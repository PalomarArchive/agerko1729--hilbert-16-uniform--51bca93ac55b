module

public import Hilbert16.Flags.RegisterVisit

@[expose] public section

/-! The phase and the two inputs determine a junction test. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Junction
open Transfer Layout
variable {n q : ℕ} {Y : Type} (p s : Junction n Y)

def inputs := map (fun x => (p.phase x,p.before x,p.after x)) p.l

def Refines := p.inputs ≤ s.inputs

lemma Refines.refl : p.Refines p := le_rfl

variable {p s} {U : Tree n Y (q+1)} {t d : ℝ}

lemma Refines.trans {r : Junction n Y} (h : p.Refines s) (g : s.Refines r) : p.Refines r := le_trans h g

lemma Refines.read (h : p.Refines s) (P : ℂ → Point n Y → Point n Y → Prop)
    (hp : ∀ᶠ x in s.l,P (s.phase x) (s.before x) (s.after x)) :
    ∀ᶠ x in p.l,P (p.phase x) (p.before x) (p.after x) :=
  h (show {v | P v.1 v.2.1 v.2.2} ∈ s.inputs from hp)

theorem Refines.term (h : p.Refines s) (hs : Expansion.Estimate s.l (fun x => (s.phase x).re)
    (Tree.crossingTerm s.after s.phase U t) d) :
    Expansion.Estimate p.l (fun x => (p.phase x).re) (Tree.crossingTerm p.after p.phase U t) d := by
  obtain ⟨C,hC⟩ := hs
  exact ⟨C,h.read (fun w _ v => ‖Complex.exp ((-t:ℝ)*w) * (U.next t).root v‖ ≤ Real.exp (C-d*w.re)) hC⟩

theorem Refines.crosses (h : p.Refines s) (hs : s.crosses U) : p.crosses U := by
  refine (Tree.crossing_iff _ _ _).mpr fun d => ?_
  obtain ⟨C,hC⟩ := (Tree.crossing_iff _ _ _).mp hs d
  let P := fun (w : ℂ) u v => ‖U.root u-∑ t ∈ U.support.cut d,Complex.exp ((-t:ℝ)*w) * (U.next t).root v‖ ≤ Real.exp (C-d*w.re)
  refine ⟨C,?_⟩
  simp only [Tree.crossingError,Expansion.Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,
    Pi.mul_apply,Expansion.weight] at hC ⊢
  exact h.read P hC

lemma Refines.before (h : p.Refines s) : map p.before p.l ≤ map s.before s.l :=
  fun E he => h.read (fun _ v _ => v ∈ E) he

lemma Refines.after (h : p.Refines s) : map p.after p.l ≤ map s.after s.l :=
  fun E he => h.read (fun _ _ v => v ∈ E) he

variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {L : Layout f l n}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {M : ℝ} {p s : Junction n (ι→ℂ)}
attribute [local irreducible] sampleBorder
lemma Refines.first (h : p.Refines s) (hs : s ∈ (Register.first L M bg y).edge q) :
    p ∈ (Register.first L M bg y).edge q := by
  obtain ⟨i,hi,he,hp,r,hr⟩ := hs
  exact ⟨i,hi,h.read (fun _ v u => u=v) he,h.read (fun z v _ => z=coord i v) hp,r,h.before.trans hr⟩

end Hilbert16.Flags.Junction
