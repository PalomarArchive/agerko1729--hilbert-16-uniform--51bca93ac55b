module

public import Hilbert16.Transfer.Annulus.Mesh
public import Hilbert16.Transfer.Root.Assigned

@[expose] public section

/-! Putting the fast rates and their signed algebraic
prefactors on a common rational mesh. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Added
open Transfer.Sector.Annulus (Charge Grid Mesh Basic)
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}

structure Assigned (S : Profile m) (E : Profile n) (β : Amplitudes n) where
  G : Grid
  slow : Fin m → ℕ
  fast : Fin n → ℕ
  cost : Fin n → ℕ
  step : ∀ i,G.s*slow i=S.r i
  rate : ∀ i,G.s*fast i=4*E.r i
  power : ∀ i,G.s*((G.K:ℝ)*fast i-cost i)=β i
  bounds : ∀ i,cost i ≤ 2*G.K*fast i

theorem assigned (hs : Bridge.listed S) (he : Bridge.listed E) (hb : ∀ i,Bridge.rational (β i)) :
    Nonempty (Assigned S E β) := by
  let a := fun i => 4*E.r i
  have hp (i) : 0 < a i := mul_pos (by norm_num) (E.positive i)
  obtain ⟨K,hK⟩ := exists_nat_gt (∑ i,|β i|/a i)
  have ha (i) : |β i| < K*a i := (div_lt_iff₀ (hp i)).mp
    ((Finset.single_le_sum (fun j _ => div_nonneg (abs_nonneg (β j)) (hp j).le) (Finset.mem_univ i)).trans_lt hK)
  let b := fun i => K*a i-β i
  let r : Unit ⊕ Fin m ⊕ Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (Sum.elim S.r (Sum.elim a b))
  have hr (i) : 0 < r i := by
    rcases i with (_|i|i|i)
    · exact zero_lt_one
    · exact S.positive i
    · exact hp i
    exact sub_pos.mpr ((le_abs_self _).trans_lt (ha i))
  have ht (i) : Bridge.rational (a i) := by
    obtain ⟨q,hq⟩ := he i
    exact ⟨4*q,by simp [a,hq]⟩
  have hu (i) : Bridge.rational (r i) := by
    rcases i with (_|i|i|i)
    · exact ⟨1,by simp [r]⟩
    · exact hs i
    · exact ht i
    obtain ⟨t,h₁⟩ := ht i
    obtain ⟨u,h₂⟩ := hb i
    exact ⟨K*t-u,by simp [r,b,h₁,h₂]⟩
  obtain ⟨s,h,k,hk⟩ := Links.common r hu hr
  have hf (i) : s*k i=r i := (mul_comm _ _).trans (hk i).2.symm
  let D := k (.inl ())
  have hD : s*D = 1 := hf (.inl ())
  have hsmall : s ≤ 1 := hD ▸ le_mul_of_one_le_right h.le (Nat.one_le_cast.mpr (hk (.inl ())).1)
  let G : Grid := ⟨s,K,D,h,hsmall,hD⟩
  let l := fun i => k (.inr (.inr (.inl i)))
  let t := fun i => k (.inr (.inr (.inr i)))
  have hl (i) : s*l i=a i := hf (.inr (.inr (.inl i)))
  have ht (i) : s*t i=K*a i-β i := hf (.inr (.inr (.inr i)))
  refine ⟨G,fun i => k (.inr (.inl i)),l,t,fun i => hf (.inr (.inl i)),hl,?_,?_⟩
  · intro i
    change s*((K:ℝ)*l i-t i)=_
    rw [mul_sub,mul_left_comm,hl,ht]; ring
  intro i
  have hi : (t i:ℝ) ≤ 2*K*l i := by
    apply le_of_mul_le_mul_left _ h
    rw [ht,mul_left_comm s,hl]
    linarith [neg_le_abs (β i),ha i]
  exact_mod_cast hi

abbrev Ix (m n : ℕ) := Fin m ⊕ Fin n
def live (m n : ℕ) : Set (Ix m n) := range Sum.inr

def slowCharge (l : Bool) (k : ℕ) : Charge := if l then {low:=k} else {high:=k}
def fastCharge (l : Bool) (k t : ℕ) : Charge := if l then {left:=k,a:=t} else {right:=k,b:=t}

namespace Assigned
variable (U : Assigned S E β)

def freq : Ix m n → Charge
  | .inl i => slowCharge (S.endAt i) (U.slow i)
  | .inr i => fastCharge (E.endAt i) (U.fast i) (U.cost i)

lemma basic (i : Ix m n) : Basic U.G (U.freq i) := by
  cases i with
  | inl i =>
    simp only [freq,slowCharge]
    cases S.endAt i <;> constructor <;> simp
  | inr i =>
    simp only [freq,fastCharge]
    cases E.endAt i <;> constructor <;> simp [U.bounds]

def mesh : Mesh (live m n) where
  G := U.G
  freq := U.freq
  basic := U.basic
  pos i h := by
    obtain ⟨j,rfl⟩ := h
    have ht : 0 < U.fast j := by
      by_contra! he
      have hv := U.rate j
      rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at hv
      linarith [E.positive j]
    simp only [freq,fastCharge]
    cases E.endAt j <;> simpa [Charge.count] using ht

end Assigned
end Hilbert16.Interior.Contour.Added
