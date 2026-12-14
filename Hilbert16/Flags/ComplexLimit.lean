module

public import Hilbert16.Flags.Convergent
public import Hilbert16.Flags.Growth

@[expose] public section

/-! Complex monomials need only separation of the real parts. -/

noncomputable section
open Function Filter Set Asymptotics Topology
namespace Hilbert16.Flags.Generated
variable {n : ℕ} {α : Type*} (Z : Fin n → α → ℂ)

def charge (a : Exponent n) (t : α) : ℂ := ∑ i, ofLex a i • Z i t

@[simp] theorem charge_zero (t : α) : charge Z 0 t = 0 := by
  change (∑ i, (0:ℝ) • Z i t) = _
  simp

theorem charge_add (a b : Exponent n) (t : α) :
    charge Z (a+b) t = charge Z a t + charge Z b t := by
  unfold charge
  change (∑ i, (ofLex a i + ofLex b i) • Z i t) = _
  simp only [add_smul,Finset.sum_add_distrib]

def character : Multiplicative (Exponent n) →* (α → ℂ) where
  toFun a t := Complex.exp (-charge Z a.toAdd t)
  map_one' := by ext; simp
  map_mul' a b := by
    ext t
    change Complex.exp (-charge Z (a.toAdd + b.toAdd) t) = _
    rw [charge_add,neg_add,Complex.exp_add]
    rfl

def heights (i : Fin n) (t : α) := (Z i t).re

theorem charge_re (a : Exponent n) :
    (fun t => (charge Z a t).re) = ∑ i, ofLex a i • heights Z i := by
  ext t
  change Complex.reCLM (∑ i, ofLex a i • Z i t) = _
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => map_smul _ _ _)

structure Separated (l : Filter α) : Prop where
  grows : ∀ i, Tendsto (heights Z i) l atTop
  apart : ∀ i j, i < j → heights Z j =o[l] heights Z i

variable {Z} {l : Filter α}

theorem Separated.grows_charge (hZ : Separated Z l) {a : Exponent n} (h : 0 < a) :
    Tendsto (fun t => (charge Z a t).re) l atTop := by
  rw [charge_re]
  obtain ⟨i,hi,hp⟩ := h
  change 0 < ofLex a i at hp
  have hs (j : Fin n) (hj : j ≠ i) (hn : ofLex a j ≠ 0) : heights Z j =o[l] heights Z i := by
    rcases lt_or_gt_of_ne hj with he | he
    · exact (hn (hi j he).symm).elim
    exact hZ.apart i j he
  apply grows_of_remainder (hZ.grows i) hp
  simpa only [add_zero] using dominant_sum (b := 0) (isLittleO_zero _ _) hs

theorem Separated.small (hZ : Separated Z l) (a : Exponent n) (ha : 0 < a) :
    Tendsto (character Z (.ofAdd a)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto (fun t => ‖Complex.exp (-charge Z a t)‖) l (𝓝 0)
  simp only [Complex.norm_exp,Complex.neg_re]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hZ.grows_charge ha))

end Hilbert16.Flags.Generated
