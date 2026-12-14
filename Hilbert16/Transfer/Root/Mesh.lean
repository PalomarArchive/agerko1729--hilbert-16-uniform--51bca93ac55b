module

public import Hilbert16.Transfer.Root.Relation
public import Hilbert16.Transfer.Sector.Scaled

@[expose] public section

/-! Rational powers in the root equation have a common positive
unit. Every active Taylor word has a positive slow charge. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}


open Alphabet Scene
abbrev Forced (I : Type) := Word (univ : Set I)

structure Mesh (I : Type) where
  s : ℝ
  D : ℕ
  pos : 0 < s
  small : s ≤ 1
  unit : s*D=1
  k : I → ℕ
  fine : ∀ i, 0 < k i
  left : I → Bool
  up : Bool

namespace Mesh
variable (U : Mesh I)

def freq (i : I) := if U.left i then (0,U.k i) else (U.k i,0)
def pitch (i : Option I) : Pitch := i.elim 0 U.freq
def sumPitch (l : List (Option I)) := (l.map U.pitch).sum
def order (l : List (Option I)) := (l.map state).sum

lemma positive {l : List (Option I)} {i : I} (hi : some i ∈ l) :
    0 < (U.sumPitch l).1+(U.sumPitch l).2 := by
  classical
  have he := ((List.perm_cons_erase hi).map U.pitch).sum_eq
  have hv := U.fine i
  rw [sumPitch,he,List.map_cons,List.sum_cons,Prod.fst_add,Prod.snd_add]
  unfold pitch freq
  cases h : U.left i <;> simp only [Option.elim_some,h,Bool.false_eq_true,↓reduceIte] <;> omega

def law : Law (Forced I) where
  s := U.s
  D := U.D
  pos := U.pos
  small := U.small
  unit := U.unit
  slope := if U.up then -1 else 1
  sign := by split_ifs <;> norm_num
  pitch i := U.sumPitch i.val
  order i := order i.val
  active w := by obtain ⟨_,hi,j,_,rfl⟩ := w.2; exact U.positive hi

def wave (q Q w : ℂ) (i : I) := if U.left i then ratio (U.s*U.k i) q w else ratio (U.s*U.k i) w Q
def parts (q Q w : ℂ) (v : Pitch) := U.law.base q Q v * power (U.law.shape v).exp w

lemma mixed (u v : Pitch) : U.parts q Q w (u+v) = U.parts q Q w u * U.parts q Q w v := by
  simp only [parts,profile_split,Prod.fst_add,Prod.snd_add,pow_add]
  ring

lemma tone (i : I) : U.parts q Q w (U.freq i) = U.wave q Q w i := by
  unfold parts freq wave
  cases U.left i <;> simp [law,Law.base,Law.shape,Profile.exp,power,Complex.exp_neg,ratio,div_eq_mul_inv,mul_comm]

lemma product (a : I → ℂ) (l : List (Option I)) (ρ : ℂ) :
    (l.map (cells (fun i => a i*U.wave q Q w i) (ρ*z))).prod =
      (l.map (cells a ρ)).prod * U.parts q Q w (U.sumPitch l) * z^order l := by
  have h₀ : U.parts q Q w 0 = 1 := by simp [parts,profile_split]
  have he (i) : cells (fun i => a i*U.wave q Q w i) (ρ*z) i =
      cells a ρ i * U.parts q Q w (U.pitch i) * z^state i := by
    cases i <;> simp [cells,pitch,h₀,tone,state]
  unfold sumPitch order
  induction l with
  | nil => simp [h₀]
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,he i,ih,mixed,pow_add]
    ring

variable [Fintype I]
def cost := 3+∑ i,U.k i

lemma size (l : List (Option I)) :
    (U.sumPitch l).1+(U.sumPitch l).2+order l + 2*l.length ≤ U.cost*l.length := by
  have hf (i) : U.k i ≤ ∑ j,U.k j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hv (i) : (U.pitch i).1+(U.pitch i).2+state i+2 ≤ U.cost := by
    cases i with
    | none => simp [pitch,state,cost]
    | some i =>
      have := hf i
      cases h : U.left i <;> simp only [pitch,freq,Option.elim_some,h,Bool.false_eq_true,↓reduceIte,state,cost] <;> omega
  unfold sumPitch order
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Prod.fst_add,Prod.snd_add,mul_add,mul_one]
    have := hv i
    omega

lemma price (i : Forced I) : 1+U.law.price i ≤ U.cost*i.val.length := by
  have h := U.size i.val
  obtain ⟨j,hj,_⟩ := i.2
  have hh := List.length_pos_of_mem hj
  simp only [Law.price,law]
  omega

end Mesh
end Hilbert16.Transfer.Sector.Root
