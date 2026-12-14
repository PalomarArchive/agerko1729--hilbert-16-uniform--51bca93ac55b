module

public import Hilbert16.Flags.Extensible

@[expose] public section

/-! # Positive lexicographic powers under enlargement of the scale list -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {g : Frame β} {n q : ℕ}
    {L : Layout f l n} {H : Layout g m q} (R : L.RateMap H)
    (a : Fin (n+1) → ℝ) {r : Fin (n+1)}

def RateMap.pushCoeff (j : Fin (q+1)) := ∑ i,if R.index i = j then a i else 0

theorem RateMap.push_head (h : Head a r) : Head (R.pushCoeff a) (R.index r) := by
  constructor
  · simp only [pushCoeff,R.inc.injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    exact h.1
  intro j hj
  unfold pushCoeff
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  · rename_i he
    exact h.2 i (R.inc.lt_iff_lt.mp (he.symm ▸ hj))
  rfl

theorem RateMap.push_sum (x : Fin (q+1) → ℂ) :
    ∑ j, R.pushCoeff a j • x j = ∑ i, a i • x (R.index i) := by
  simp only [pushCoeff,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (R.index i) (Finset.mem_univ _)]
  · simp
  exact fun j _ hj => by rw [ite_eq_right hj.symm,zero_smul]

theorem power_last {Y : Type} (x : Point n Y) :
    powerFn (exponent (Fin.last n) a) x = Complex.exp (-∑ i, a i • x.1 i) := by
  change Complex.exp (-∑ i : Fin (n+1), a i.rev • x.1 i.rev) = _
  apply congrArg (fun x => Complex.exp (-x))
  refine Finset.sum_bij (fun i _ => i.rev) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ h
    simpa using congrArg Fin.rev h
  exact fun i _ => ⟨i.rev,Finset.mem_univ _,Fin.rev_rev _⟩

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {y : Y}

theorem UniformAction.power {a : Fin (n+1) → ℝ} (h : 0 < exponent (Fin.last n) a) :
    L.UniformAction y (powerFn (exponent (Fin.last n) a)) 0 := by
  intro β m _ f q H R hR X _ _ _ _ _ c x hc
  obtain ⟨u,hu,he⟩ := h
  have ha : Head a u.rev := by
    refine ⟨he,fun j hj => ?_⟩
    have hk : j.rev < u := by simpa using Fin.rev_lt_rev.mpr hj
    have hh := hu j.rev hk
    change 0 = a j.rev.rev at hh
    simpa using hh.symm
  let b := R.pushCoeff a
  have hd : 0 < exponent (Fin.last q) b := exponent_pos (Fin.le_last _) (R.push_head a ha)
  have ht : (powerFn (exponent (Fin.last n) a) ∘ R.project (Prod.snd : X × Y → Y)) =
      powerFn (exponent (Fin.last q) b) := by
    funext w
    simp only [comp_apply,power_last,b,R.push_sum]
    rfl
  rw [ht]
  exact JetDisplaced.power hd

end Hilbert16.Flags.Layout
