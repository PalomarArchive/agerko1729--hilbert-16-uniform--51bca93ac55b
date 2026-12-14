module

public import Mathlib.Order.Filter.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! The backstep and side exponent precede the width threshold.
Independent finite thresholds on both predictor orders, and a
late anchor condition, can then be imposed simultaneously. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags
variable {α : Type} (l : Filter α)

structure PanelGate where
  width : ℝ → ℝ → ℝ
  predictor : ℝ → ℝ → ℝ → ℕ
  restore : ℝ → ℝ → ℝ → ℕ → ℕ
  anchors : ℝ → ℝ → ℝ → Set α
  large : ∀ A B p,anchors A B p ∈ l

namespace PanelGate
variable {l} (a b c : PanelGate l)

def basic (l : Filter α) (M : ℝ) : PanelGate l :=
  ⟨fun _ _ => M,fun _ _ _ => 0,fun _ _ _ _ => 0,fun _ _ _ => univ,fun _ _ _ => univ_mem⟩

instance : Nonempty (PanelGate l) := ⟨basic l 0⟩

instance : Preorder (PanelGate l) where
  le a b := a.width ≤ b.width ∧ a.predictor ≤ b.predictor ∧ a.restore ≤ b.restore ∧ b.anchors ≤ a.anchors
  le_refl _ := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  le_trans _ _ _ h g := ⟨le_trans h.1 g.1,le_trans h.2.1 g.2.1,le_trans h.2.2.1 g.2.2.1,le_trans g.2.2.2 h.2.2.2⟩

def join : PanelGate l :=
  ⟨a.width ⊔ b.width,a.predictor ⊔ b.predictor,a.restore ⊔ b.restore,a.anchors ⊓ b.anchors,
    fun A B p => inter_mem (a.large A B p) (b.large A B p)⟩

lemma join_left : a ≤ a.join b := ⟨le_sup_left,le_sup_left,le_sup_left,inf_le_left⟩
lemma join_right : b ≤ a.join b := ⟨le_sup_right,le_sup_right,le_sup_right,inf_le_right⟩
instance : IsDirected (PanelGate l) (· ≤ ·) := ⟨fun a b => ⟨a.join b,a.join_left b,a.join_right b⟩⟩

def Enables (A B p : ℝ) (d k : ℕ) :=
  a.width B p ≤ A ∧ a.predictor A B p ≤ d ∧ a.restore A B p d ≤ k

def Admits (A B p : ℝ) (x : α) := a.width B p ≤ A ∧ x ∈ a.anchors A B p

variable {a b c} {A B p : ℝ} {d k : ℕ} {x : α}
lemma Enables.weaken (h : b.Enables A B p d k) (ha : a ≤ b) : a.Enables A B p d k :=
  ⟨(ha.1 _ _).trans h.1,(ha.2.1 _ _ _).trans h.2.1,(ha.2.2.1 _ _ _ _).trans h.2.2⟩

lemma Admits.weaken (h : b.Admits A B p x) (ha : a ≤ b) : a.Admits A B p x :=
  ⟨(ha.1 _ _).trans h.1,ha.2.2.2 _ _ _ h.2⟩

lemma admits_late (h : a.width B p ≤ A) : ∀ᶠ x in l,a.Admits A B p x :=
  Filter.Eventually.mono (a.large A B p) fun _ hx => ⟨h,hx⟩

theorem enables_late (a : PanelGate l) (B p : ℝ) :
    ∀ᶠ A in atTop,∀ᶠ d in atTop,∀ᶠ k in atTop,a.Enables A B p d k := by
  filter_upwards [eventually_ge_atTop (a.width B p)] with A hA
  filter_upwards [eventually_ge_atTop (a.predictor A B p)] with d hd
  exact (eventually_ge_atTop _).mono fun _ hk => ⟨hA,hd,hk⟩

end PanelGate
end Hilbert16.Flags
