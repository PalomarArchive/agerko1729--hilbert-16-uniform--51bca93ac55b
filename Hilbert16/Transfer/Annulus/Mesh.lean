module

public import Hilbert16.Transfer.Annulus.Site
public import Hilbert16.Transfer.Sector.Scaled

@[expose] public section

/-! Lifting the annular charge mesh to active Taylor words. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Alphabet
variable {H : Set I}

structure Basic (G : Grid) (c : Charge) : Prop where
  first : c.a ≤ 2*G.K*c.left
  last : c.b ≤ 2*G.K*c.right
  up : c.up=0
  down : c.down=0

lemma Basic.zero (G : Grid) : Basic G {} := by constructor <;> simp
lemma Basic.add {G : Grid} {c d : Charge} (hc : Basic G c) (hd : Basic G d) : Basic G (c.plus d) := by
  obtain ⟨_,_,_,_⟩ := hc
  obtain ⟨_,_,_,_⟩ := hd
  constructor <;> simp only [Charge.plus,mul_add] <;> omega

structure Mesh (H : Set I) where
  G : Grid
  freq : I → Charge
  basic : ∀ i,Basic G (freq i)
  pos : ∀ i ∈ H,0 < (freq i).count

namespace Mesh
variable (U : Mesh H)

def pitch (i : Option I) := i.elim {} U.freq
def total (U : Mesh H) : List (Option I) → Charge
  | [] => {}
  | i::w => (U.pitch i).plus (U.total w)
def order (l : List (Option I)) := (l.map state).sum

lemma valid (l : List (Option I)) : Basic U.G (U.total l) := by
  induction l with
  | nil => exact Basic.zero U.G
  | cons i l ih =>
    refine Basic.add ?_ ih
    cases i
    · exact Basic.zero U.G
    exact U.basic _

lemma positive {l : List (Option I)} {i : I} (hi : i∈H) (hv : some i ∈ l) : 0 < (U.total l).count := by
  induction l with
  | nil => simp at hv
  | cons j l ih =>
    rw [total,Charge.count_plus]
    rcases List.mem_cons.mp hv with rfl | hj
    · exact (U.pos i hi).trans_le (Nat.le_add_right _ _)
    exact (ih hj).trans_le (Nat.le_add_left _ _)

def law : Law (Word H) where
  G := U.G
  pitch w := U.total w.val
  order w := order w.val
  pos w := by obtain ⟨_,hi,j,hj,rfl⟩ := w.2; exact U.positive hj hi
  first w := (U.valid _).first
  last w := (U.valid _).last
  noUp w := (U.valid _).up
  noDown w := (U.valid _).down

lemma product {I' : Type} (A : Site I') (a : I → ℂ) (l : List (Option I)) (ρ : ℂ) :
    (l.map (cells (fun i => a i*A.tone (U.freq i) w) (ρ*z))).prod =
      (l.map (cells a ρ)).prod * A.tone (U.total l) w * z^order l := by
  have he (i) : cells (fun i => a i*A.tone (U.freq i) w) (ρ*z) i =
      cells a ρ i * A.tone (U.pitch i) w * z^state i := by
    cases i <;> simp [cells,pitch,state]
  unfold order
  induction l with
  | nil => simp [total]
  | cons i l ih => simp only [List.map_cons,List.sum_cons,List.prod_cons,total,he i,ih,A.tone_add,pow_add]; ring

variable [Fintype I]
def rate (i : Option I) := U.G.size (U.pitch i)+(U.pitch i).count+state i
def cost := 1+U.G.D+∑ i,U.rate i

lemma size (l : List (Option I)) :
    U.G.size (U.total l)+(U.total l).count+order l + (1+U.G.D)*l.length ≤ U.cost*l.length := by
  have hf (i) : 1+U.G.D+U.rate i ≤ U.cost :=
    Nat.add_le_add_left (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) _
  unfold order
  induction l with
  | nil => simp [total,Grid.size,Charge.count]
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,total,Grid.size_plus,Charge.count_plus,mul_add,mul_one]
    have ht := hf i
    unfold rate at ht
    omega

lemma price (i : Word H) : U.law.cost i ≤ U.cost*i.val.length := by
  have h := U.size i.val
  obtain ⟨j,hj,_⟩ := i.2
  have hh := Nat.mul_le_mul_left (1+U.G.D) (List.length_pos_of_mem hj)
  simp only [Law.cost,law]
  omega

end Mesh
end Hilbert16.Transfer.Sector.Annulus
