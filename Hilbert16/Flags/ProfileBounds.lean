module

public import Hilbert16.Flags.ProfileRecord
public import Hilbert16.Flags.Intrinsic.RegisterRestriction

@[expose] public section

/-! Passing to sufficiently restrictive tests of a profile
gives simultaneous control of all its constraints. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open DiscEstimate
variable {J K : Set (ι→ℂ)} {C H : L.Register bg y} {j : ι} {E : Tree n (ι→ℂ) (n+1)}
    {a : ℂ} {W : Window a} {S : Set ℂ} {ξ : Sight L bg y i}
local notation "𝒟" => Tree.root (D.centralBranch (i.val+1))
local notation "δs" => (𝓝[>] (0:ℝ))
local notation "𝒥" => Tree.branch_fits

variable {g : β → L.Register bg y}

def Tightens (C : L.Register bg y) (J : Set Y) (m : Filter β) (g : β → L.Register bg y) :=
  (∀ᶠ x in m,(g x).Refines C) ∧ ∀ U : Tree n Y (n+1),C.panel.Fits J U → U.Clean →
    ∀ S ∈ 𝓝 (U.centerValue (lift y)),∀ᶠ x in m,(g x).Inside S U

variable (hh : Tightens C J m g)
include hh

theorem Tightens.fits (hd : C.panel.Fits J D) : ∀ᶠ x in m,(g x).panel.Fits J D :=
  hh.1.mono fun _ h => ⟨hd.legal,h.checked hd.checked⟩

theorem Entry.safe (R : P.Entry C J v D) : ∀ᶠ x in m,P.SafeAt (g x) v D := by
  obtain ⟨W⟩ := DiscEstimate.window R.value
  filter_upwards [hh.fits R.fit,hh.2 R.slope R.valid R.positive _ (safe_mem W)] with x hp hW i ξ hs
  have ht := inside_test hW hs
  have hf := (g x).fields_at.mp (Tree.branch_fits hp i.isLt).root ξ hs
  rw [R.slopes] at ht
  rw [R.rows] at hf
  exact hf.and (ht.mono fun _ h => ⟨_,W,h⟩)

theorem Record.safety (h : P.Record C J) : ∀ᶠ x in m,P.Safety (g x) := by
  obtain ⟨-,h⟩ := h
  induction P with
  | empty => exact .of_forall fun _ => trivial
  | step P v D ih => exact (ih h.1).and (h.2.some.safe hh)

theorem Record.speed (h : P.Record C J)
    (hd : C.panel.Differentiates J ((P.motion L bg v).sense L bg) (P.motion L bg v).atTip (n+1)) :
    ∀ᶠ x in m,P.Limited (g x) v := by
  choose U hu hj using h.1
  let E j := (GraphTangent.derivative hd (hu j) (hj j).1).some
  let a := fun j => (E j).tree.centerValue (lift y)
  let b := ‖a‖+1
  have hb : 0 ≤ b := by dsimp only [b];positivity
  have ha (j : ι) : {z : ℂ | ‖z‖ < b} ∈ 𝓝 (a j) :=
    continuous_norm.continuousAt.tendsto.eventually_lt_const ((norm_le_pi_norm a j).trans_lt (lt_add_one _))
  have ht (j : ι) := hh.2 (E j).tree (E j).fits (E j).clean _ (ha j)
  filter_upwards [eventually_all.mpr ht] with x hx
  exact limited_of_derivatives hj E hx hb

theorem Record.checks (h : P.Record C J)
    (hd : C.panel.Differentiates J ((P.motion L bg v).sense L bg) (P.motion L bg v).atTip (n+1))
    (ht : C.panel.Fits J D) (hc : D.Clean) (hp : (P.motion L bg v).partialTip D (lift y) ≠ 0) :
    ∀ᶠ x in m,P.Checks (g x) v D := by
  have he := Entry.latest ht hc (GraphTangent.derivative hd ht hc).some hp
  have hr : (P.step v D).Record C J := ⟨h.1,h.2,he⟩
  exact (hr.safety hh).and (h.speed hh hd)

end Profile
end Hilbert16.Flags.Layout
