module

public import Hilbert16.Transfer.Annulus.Credit
public import Hilbert16.Transfer.Annulus.Transport

@[expose] public section

/-! A common index and a charge-dependent constant for the
two lateral jets. -/

noncomputable section
namespace Hilbert16.Transfer.Sector.Annulus
open Set Filter Topology Function
variable {I Y : Type} {q Q z w : ℂ} {M b r s t x : ℝ} {σ : Bool}

namespace Law
variable (L : Law I) (p : Path I) (u : Act I) (o : Bool) (i : I)
variable (k : ℕ)
open Site (extra extra_nonneg)

abbrev index := (L.level p).high
abbrev shape := L.G.shape (L.level p)
def loss := L.scale+2+20*L.G.shift
def priceK := 3*overhead k*Real.exp (8*L.G.shift*(extra L.G k+1)^2+extra L.G k)

lemma priceK_pos : 0 < L.priceK k := by unfold priceK; have := overhead_pos k; positivity
lemma loss_pos : 0 < L.loss := by unfold loss; linarith [L.scales.1,L.G.room.1,L.G.room.2]
lemma limits : L.index p ≤ L.extent p ∧ (L.shape p).size ≤ L.extent p := by
  have h := (L.size p).1
  constructor
  · unfold index; unfold Grid.size at h; omega
  rw [shape,Grid.size_eq]
  exact (mul_le_of_le_one_left (by positivity) L.G.small).trans (Nat.cast_le.mpr (by omega))

lemma high (hk : (L.level p).common ≤ k) :
    (L.shape p).high ≤ L.G.s*L.index p+extra L.G k := by
  have hu := (L.bounds p).2.2.2.1.trans hk
  have ht := mul_le_of_le_one_left (by positivity : 0 ≤ 2*(L.G.K:ℝ)*(L.level p).common) L.G.small
  simp only [shape,Grid.shape,extra,index]
  linarith only [ht,mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ).mpr hk) (Nat.cast_nonneg (α:=ℝ) L.G.K),
    Nat.cast_le (α:=ℝ).mpr hu,Nat.cast_nonneg (α:=ℝ) k]

lemma bound (hp : L.Good p) (hk : (L.level p).common ≤ k) :
    3*L.amount p*(L.shape p).reserve L.G.shift (extra L.G k) (L.index p) ≤
      L.priceK k*Real.exp (L.loss*L.extent p) := by
  have ht := L.uniform p k hp hk
  have ha := overhead_pos k
  have he : 0 ≤ L.G.shift := by linarith [L.G.room.1,L.G.room.2]
  have hg : (L.shape p).size + L.index p ≤ 2*L.extent p :=
    by linarith [(L.limits p).2,Nat.cast_le (α:=ℝ).mpr (L.limits p).1]
  let b := 8*L.G.shift*(extra L.G k+1)^2+extra L.G k
  change 3*_ *Real.exp (b+10*L.G.shift*((L.shape p).size+L.index p)) ≤ _
  calc
    _ ≤ 3*(overhead k*Real.exp ((L.scale+2)*L.extent p))*Real.exp (b+10*L.G.shift*(2*L.extent p)) := by gcongr
    _ = _ := by
      change _=3*overhead k*Real.exp b*Real.exp (L.loss*L.extent p)
      rw [show L.loss*L.extent p=(L.scale+2)*L.extent p+10*L.G.shift*(2*L.extent p) by unfold loss; ring,
        Real.exp_add b,Real.exp_add ((L.scale+2)*L.extent p)]; ring

lemma unit_bound (hp : L.Good p) (hk : (L.level p).common ≤ k) (hw : w ∈ (L.G.region σ).region) :
    ‖(L.parameter σ p).unit (L.shape p).exp w‖ ≤
      L.priceK k*Real.exp (L.loss*L.extent p)*growth L.G.s (L.index p) w := by
  have ht := (L.parameter_guard p σ).unit_estimate L.G.pos.le L.G.small (extra_nonneg _ _) (L.high p k hk) hw 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (L.bound p k hp hk) (Real.exp_pos _).le)
  simpa [Gevrey.major,Gevrey.sum_zero,growth] using ht

end Law
end Hilbert16.Transfer.Sector.Annulus
