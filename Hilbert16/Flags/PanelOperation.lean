module

public import Hilbert16.Flags.PanelRing

@[expose] public section

/-! An analytic operation can be applied whenever the limiting
values stay in its domain and its ordinary coefficients
belong to the field algebra on each central level. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
local notation "X" => Point n Y
local notation "Ω" => X → ℂ

namespace Panels
variable {P : Panels n Y} {I : Type} {T : I → Tree n Y (q+1)}

theorem Fits.mixed_child (h : ∀ i,P.Fits J (T i)) (hd : P.Fits J D) (w : List I) (t : ℝ) :
    P.Fits J ((Tree.mixed T D w).next t) := by
  induction w generalizing t with
  | nil =>
    change P.Fits J (if t = 0 then D else 0)
    split
    · exact hd
    exact Fits.zero
  | cons i w ih =>
    have hv (s) : P.Fits J ((T i).increment.next s) := by
      change P.Fits J (if s = 0 then 0 else (T i).next s)
      split
      · exact Fits.zero
      exact (h i).next _
    exact Fits.sum ((T i).increment.support.pairs (Tree.mixed T D w).support t) fun u _ =>
      (hv u.1).product (ih u.2)

variable [Fintype I] [DecidableEq I] {S : Set (I → ℂ)}
    {F : (I → ℂ) → ℂ} {D : I → Tree n Y q}

def Operands (P : Panels n Y) (S : Set (I → ℂ)) : {q : ℕ} → (I → Tree n Y q) → Prop
  | 0,D => ∀ f,AnalyticOnNhd ℂ f S → f ∘ Tree.feed D ∈ P.fields 0
  | q+1,D => (∀ f,AnalyticOnNhd ℂ f S → f ∘ Tree.feed D ∈ P.fields (q+1)) ∧
      (∀ p ∈ P.casesAt q,∃ K ⊆ S,IsCompact K ∧ ∀ᶠ u in p.l,Tree.feed (Tree.centers D) (p.after u) ∈ K) ∧
      Operands P S (Tree.centers D)

theorem Fits.operation (h : ∀ i,P.Fits J (D i)) (hd : ∀ i,(D i).Clean)
    (ht : MapsTo (Tree.tipFeed D) J S) (hp : P.Operands S D) (hf : AnalyticOnNhd ℂ F S) :
    P.Fits J (Tree.operation D hd F) := by
  induction q generalizing F with
  | zero =>
    refine ⟨Tree.legal_operation D hd F (fun i => (h i).legal) ht hf,?_⟩
    change (Tree.operation D hd F).root ∈ P.fields 0
    rw [Tree.operation_root];exact hp F hf
  | succ q ih =>
    have hl (i) := (h i).legal
    refine ⟨Tree.legal_operation D hd _ hl ht hf,?_,fun p hP => ?_,fun t => ?_⟩
    · rw [Tree.operation_root];exact hp.1 F hf
    · obtain ⟨K,hk,hc,he⟩ := hp.2.1 p hP
      exact Tree.Crossing.operation hl hd (fun i => (h i).checked.2.1 p hP) p.large ht hf hc hk he
    have hc : ∀ i,(Tree.centers D i).Clean := fun i => (hd i).2
    let H := fun w => Tree.operation (Tree.centers D) hc (Generated.divided F w)
    have hh (w) : P.Fits J (H w) :=
      ih (fun i => (h i).next 0) hc ht hp.2.2 (Generated.analytic_divided hf w)
    exact (Fits.sum ((Tree.local_terms D H hd).index t) fun w _ => Fits.mixed_child h (hh w) w t).checked

end Panels

end Hilbert16.Flags
