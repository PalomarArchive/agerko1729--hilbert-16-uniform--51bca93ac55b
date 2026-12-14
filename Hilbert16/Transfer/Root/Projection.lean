module

public import Hilbert16.Transfer.Root.Packet

@[expose] public section

/-! The exponent split at the inner and outer endpoints. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Root
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

open Law
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y}
  {L : Law I} {ε μ κ : ℝ}
namespace Scene
variable (H : Scene L J b ε μ) (k : Role) (out : Bool) (p : Twig I)
  {y : Y} {v : Args Y}


def ratio (s : ℝ) (q Q : ℂ) := power s q / power s Q
lemma ratio_ne (s q Q) : ratio s q Q ≠ 0 := div_ne_zero (power_nz _ _) (power_nz _ _)
lemma power_mul_nat (s : ℝ) (j : ℕ) (q : ℂ) : power (s*j) q = power s q ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ,mul_add,mul_one,power_add,ih,pow_succ]

lemma profile_split (L : Law I) (j : Pitch) (w q Q : ℂ) :
    L.base q Q j * power (L.shape j).exp w =
    (ratio L.s w Q)^j.1 * (ratio L.s q Q / ratio L.s w Q)^j.2 := by
  unfold base ratio
  simp only [shape,Profile.exp,add_zero,power_sub,power_mul_nat,div_pow]
  field_simp [power_nz]

def args (out : Bool) (s : ℝ) (y : Y) (q Q w z : ℂ) : Args Y :=
  (y,ratio s q Q,if out then ratio s w Q else 1,z)
def coord (out : Bool) (s : ℝ) (q Q : ℂ) := if out then 1 else ratio s q Q

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma activity_eq (L : Law I) (j : Pitch) {out : Bool} (ho : out=false → w=q) :
    (coord out L.s q Q)^j.1 * activity out (args out L.s y q Q w z) j =
      L.base q Q j*power (L.shape j).exp w := by
  rw [profile_split]
  cases out
  · rw [ho rfl]; simp [coord,activity,ratio_ne]
  simp [coord,activity,args]

def pick (k : Role) (out : Bool) (σ : Bool) (κ : ℝ) (y : Y) (q Q w z : ℂ) :=
  (coord out L.s q Q)^k.offset *
    (H.rows k out).read σ (κ-k.offset) w (coord out L.s q Q) (args out L.s y q Q w z)

def atom (A : Site I) (k : Role) (p : Twig I) (w z : ℂ) :=
  A.u p * (Role.K A.L A.b A.side k p).funOf w * (if k=.value then z^A.L.degree p else 1)

variable {out}
theorem pick_sum (ho : out=false → w=q) (hw : w ∈ (half σ b).region)
    (hv : args out L.s y q Q w z ∈ box J) :
    HasSum (fun p => cut κ (L.level p).1 (atom (H.site σ y q Q) k p w z))
      (H.pick k out σ κ y q Q w z) := by
  let x := coord out L.s q Q
  let v := args out L.s y q Q w z
  have ht := ((H.packet k out).read hw hv (κ-k.offset) x).mul_left (x^k.offset)
  refine ht.congr_fun ?_
  intro p
  let t := (L.level p).1
  let K := Role.K L b σ k p
  let d := (L.shape (L.level p)).exp
  let c := if k=.value then z^L.degree p else 1
  change Gevrey.gate κ t*(H.coef p y * L.base q Q (L.level p) * K.funOf w * c) =
    x^k.offset*(Gevrey.gate (κ-k.offset) (t-k.offset) * (x^(t-k.offset) *
      (H.coef p y * activity out v (L.level p) * c * K.unit d w)))
  by_cases hi : k.offset ≤ t
  · have he : Gevrey.gate (κ-k.offset) (t-k.offset)=Gevrey.gate κ t := by
      unfold Gevrey.gate; rw [Nat.cast_sub hi]; ring_nf
    have hf : x^k.offset*x^(t-k.offset)=x^t := by rw [← pow_add,Nat.add_sub_of_le hi]
    have hh := activity_eq (y:=y) (z:=z) (Q:=Q) L (L.level p) ho
    change x^t * activity out v (L.level p) = L.base q Q (L.level p)*power d w at hh
    rw [he]
    symm
    calc
      _ = Gevrey.gate κ t * H.coef p y * c * (x^t * activity out v (L.level p)) * K.unit d w := by rw [← hf]; ring
      _ = _ := by rw [hh,Kernel.unit]; field_simp [power_nz]
  have hk : k=.log ∧ t=0 := by cases k <;> simp [Role.offset] at hi ⊢; omega
  have hn : K.funOf w = 0 := by unfold K; rw [hk.1]; exact Role.no_log _ _ _ _ hk.2 w
  simp [Kernel.unit,hn]

end Scene
end Hilbert16.Transfer.Sector.Root

