module

public import Hilbert16.Flags.Register

@[expose] public section

/-! The initial register takes both kinds of receding
interfaces. The full tree uses one freezing threshold. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
attribute [local irreducible] sampleBorder

namespace Register
variable (L bg y M)

def first : L.Register bg y where
  active i := {s | ∀ F,L.FrozenOn M y bg i F → s.Tests F}
  edge q := {j | ∃ i : Fin (n+1),i.val = q ∧ j.after =ᶠ[j.l] j.before ∧
    j.phase =ᶠ[j.l] coord i ∘ j.before ∧ ∃ side,Tendsto j.before j.l (L.sampleBorder y bg i side)}

variable {L bg y M} {q : ℕ} {J : Set (ι→ℂ)} {h : q+1 ≤ n+1}
    {D : Tree n (ι→ℂ) (q+1)}

theorem first_crossing (hd : L.BorderTree y bg D h) (j : Junction n Y) (hj : j ∈ (first L M bg y).edge q) :
    j.crosses D := by
  obtain ⟨i,hi,hx,hz,s,hb⟩ := hj
  have he : i = top h := Fin.ext hi
  subst i
  refine (Tree.crossing_iff _ _ _).mpr fun d => ?_
  obtain ⟨C,hC⟩ := hd.1 s d
  refine ⟨C,?_⟩
  filter_upwards [hx,hz,hb.eventually hC] with z hx hz hC
  have he : Tree.crossingError j.before j.after j.phase D d z = sideTail (top h) D d (j.before z) := by
    have hh := congrFun (crossing_sideTail j.before D (top h) d) z
    simp only [Tree.crossingError,Expansion.Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
      Expansion.weight,hx,hz] at *
    exact hh
  change ‖Tree.crossingError _ _ _ _ _ z‖ ≤ Real.exp (C-d*(j.phase z).re)
  rw [he,hz]; exact hC

end Register
variable {q : ℕ} {J : Set (ι→ℂ)} {D : Tree n (ι→ℂ) q} {h : q ≤ n+1}

theorem TargetTree.register (hd : L.TargetTree M y bg J D h) :
    (Register.first L M bg y).panel.Fits J D := by
  induction q with
  | zero => exact ⟨hd.legal,Register.fields_zero _⟩
  | succ q ih =>
    refine ⟨hd.legal,?_,Register.first_crossing (M:=M) hd.border,fun t => (ih (hd.next t)).checked⟩
    exact (Register.fields_at _ (i:=top h)).mpr fun s hs => hs D.root hd.frozen.1
end Hilbert16.Flags.Layout
