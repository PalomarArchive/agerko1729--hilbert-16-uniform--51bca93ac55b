module

public import Hilbert16.Interior.BridgeCorners

@[expose] public section

/-! # Analytic extension to the finite corners of additive actions -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac Hilbert16.Interior.Additive
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {O : Domain Q} {K : Set Q} {ρ R : ℝ} {n m : ℕ}

theorem action_closed {X : Type} [TopologicalSpace X] {V : Set X} {v : X → Additive.Params} {x : X}
    (hx : x ∈ closure V) (hv : Continuous v) {q δ : ℝ} (hq : 0 < q) (hd : 0 < δ) (hs : δ < 1/2)
    (h : ∀ y ∈ V, v y ∈ (Additive.domain q δ).U) : Corner (v x) ∧ q ≤ lower (v x) := by
  have hr y hy := (Additive.mem_domain q δ hd.le).mp (h y hy)
  have hp := closed_bound hx continuous_const hv.fst (fun y hy => (hr y hy).1.le)
  exact ⟨⟨hq.trans_le hp,closed_bound hx hv.fst hv.snd.fst (fun y hy => (hr y hy).2.1.le),
    (closed_bound hx hv.snd.snd.abs continuous_const (fun y hy => (hr y hy).2.2.le)).trans_lt hs⟩,hp⟩

abbrev largeAtom {B : Box Q n} (A : Additive.Kit B O K ρ R) (hk : IsClosed K) (hq : 0 < A.low)
    (hs : A.width < 1/2) (up : Bool) : Atom where
  A := space (Additive.Input Q n × ℝ)
  B := space ℝ
  box := A.domain.U
  openBox := A.domain.isOpen
  f := endpoint ((Additive.kernel B.layers up).field B.f)
  extension := by
    intro w hw
    have hi (x) (hx : x ∈ A.domain.U) := (mem_inputBox _ A.positive A.G.pos x).mp hx
    have ha := action_closed hw continuous_fst.snd.snd hq A.pos hs (fun x hx => (hi x hx).2.2.1)
    exact (Additive.solve _ up A.G (w := w.1) ha.1
      (closed_value hw continuous_fst.fst hk (fun x hx => A.subset (hi x hx).1))
      (closed_bound hw continuous_fst.snd.fst.norm continuous_const (fun x hx => (hi x hx).2.1.le))
      (closed_bound hw continuous_snd.abs continuous_const (fun x hx => (hi x hx).2.2.2.le))).2.2

abbrev annulusAtom {S : Profile m} {E : Profile n} {β : Amplitudes n}
    {f : KernelArg (Q × Amplitudes m) n → ℝ} {d δ : ℝ}
    (G : Annulus.Kit f K d ρ R S E β) (hk : IsClosed K) (ho : O.U ⊆ K) (hd : 0 < δ) (hs : δ < 1/2) : Atom where
  A := space (Annulus.Arg Q m n × ℝ)
  B := space ℝ
  box := (G.dom O δ).U
  openBox := (G.dom O δ).isOpen
  f := endpoint ((Annulus.kernel S E β).field f)
  extension := by
    intro w hw
    have hi (x) (hx : x ∈ (G.dom O δ).U) := (G.mem_dom O δ x).mp hx
    have ha := action_closed hw continuous_fst.snd.snd G.positive hd hs (fun x hx => (hi x hx).2.2.2.1)
    have h : Annulus.At S E β G.G w.1 :=
      ⟨ha.1,closed_value hw continuous_fst.fst.fst hk (fun x hx => ho (hi x hx).1),
       (le_div_iff₀ (Real.exp_pos _)).mp (closed_bound hw continuous_fst.fst.snd.norm continuous_const
        (fun x hx => (hi x hx).2.1.le)),
       (le_div_iff₀ (Real.exp_pos _)).mp (closed_bound hw continuous_fst.snd.fst.norm continuous_const
        (fun x hx => (hi x hx).2.2.1.le)),
       fun i => (G.slope i).trans (mul_le_mul_of_nonneg_right ha.2 (E.positive i).le)⟩
    exact (h.solve (closed_bound hw continuous_snd.abs continuous_const (fun x hx => (hi x hx).2.2.2.2.le))).2.2

end Hilbert16.Interior.Bridge
