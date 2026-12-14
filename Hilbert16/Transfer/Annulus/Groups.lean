module

public import Hilbert16.Transfer.Annulus.Window

@[expose] public section

/-! Regrouping summable families by primitive pairs. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}


abbrev Node (I : Type) := Path I × Act I
def path (o : Bool) (j : Node I) := (j.2,o)::j.1
lemma path_injective (o : Bool) : Injective (path (I:=I) o) := by
  intro a b h
  obtain ⟨h₁,h₂⟩ := List.cons.inj h
  exact Prod.ext h₂ (congrArg Prod.fst h₁)

def unpack (I : Type) : Unit ⊕ Node I ⊕ Node I ≃ Path I where
  toFun | .inl _ => [] | .inr (.inl j) => path false j | .inr (.inr j) => path true j
  invFun | [] => .inl () | (u,false)::p => .inr (.inl (p,u)) | (u,true)::p => .inr (.inr (p,u))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨_,_|_⟩,_⟩) <;> rfl

lemma split {f : Path I → ℂ} (h : Summable f) :
    HasSum (fun j => f (path false j)+f (path true j)) ((∑' p,f p) - f []) := by
  have hu := (h.comp_injective (path_injective false)).hasSum
  have hv := (h.comp_injective (path_injective true)).hasSum
  have hi : HasSum f (f [] + ((∑' j,f (path false j))+(∑' j,f (path true j)))) := by
    apply (unpack I).hasSum_iff.mp
    exact HasSum.sum (by simp [unpack,comp_def]) (HasSum.sum hu hv)
  rw [hi.tsum_eq,add_sub_cancel_left]
  exact hu.add hv

lemma Budget.charges {L : Law I} {ε μ : ℝ} (B : Budget L ε μ) : Summable B.charge := by
  have hb : HasSum B.charge ((1/16:ℝ)+(1/16+∑' i,B.V i)) := by
    apply (symbol I).hasSum_iff.mp
    exact HasSum.sum (by simp [symbol,Budget.charge,comp_def]) (HasSum.sum (by simp [symbol,Budget.charge,comp_def]) B.sums.hasSum)
  exact hb.summable

namespace Site
variable (A : Site I) (k : ℕ) (κ : ℝ) (f : Path I → ℂ)

lemma packets (h : Summable (fun p => A.gate k κ p*f p)) :
    HasSum (fun j : Node I => A.packet k κ f j.1 j.2)
      ((∑' p,A.gate k κ p*f p)-A.gate k κ []*f []) :=
  (split h).congr_fun (fun j => A.packet_eq j.1 j.2 k κ f)

lemma allIn (h : Summable (fun i => A.drive i w z)) (p : Path I) :
    HasSum (fun u => A.incoming p u w z) (A.variation p w z (A.RHS w z)) := by
  rw [variation,show A.sharp p w z*A.RHS w z + A.bend p w z+A.lower p w z =
    A.bend p w z+(A.lower p w z + A.sharp p w z*A.RHS w z) by ring]
  apply (symbol I).hasSum_iff.mp
  exact HasSum.sum (by simp [symbol,incoming,comp_def])
    (HasSum.sum (by simp [symbol,incoming,comp_def]) (h.hasSum.mul_left _))

lemma variation_empty (b : ℂ) : A.variation [] w z b = b := by
  simp [variation,sharp,term,value,bend,lower,Law.degree,Law.level,Grid.speed,logs,plain]

end Site
end Hilbert16.Transfer.Sector.Annulus
