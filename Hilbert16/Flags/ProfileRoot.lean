module

public import Hilbert16.Flags.ProfileOffsets
public import Hilbert16.Flags.NearestZero

@[expose] public section

/-! The restored point is selected jointly in the space of all
previously solved ordinary displacements. -/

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


variable (P L bg q)

def point (x : X) (a : Y) := L.rebuild bg (x.1,a)

def Root (x : X) (a : Y) :=
  a-x.2 ∈ P.offsets ∧ P.solves q (point L bg x a)

def restore (x : X) := x.2 + nearestZero (fun w : Y => if P.Root L bg q x (x.2+w) then 0 else (1:ℕ))

def shift (v : Y) (x : X) (c : ℂ) : X := (x.1,x.2+c • v)

structure Section (u : X) (b : Y) (s : X → Y) : Prop where
  base : s u = b
  continuous : ContinuousAt s u
  graph : ∀ᶠ p in 𝓝 (u,b),P.Root L bg q p.1 p.2 ↔ p.2 = s p.1

variable {P L bg q}

omit [Fintype ι] in
theorem Section.here (h : P.Section L bg q u b s) : P.Root L bg q u b :=
  h.graph.self_of_nhds.mpr h.base.symm

omit [Fintype ι] in
theorem Section.near (h : P.Section L bg q u b s) : ∀ᶠ x in 𝓝 u,P.Root L bg q x (s x) := by
  have ht : Tendsto (fun x => (x,s x)) (𝓝 u) (𝓝 (u,b)) := h.base ▸ continuousAt_id.prodMk h.continuous
  exact (ht.eventually h.graph).mono fun _ h => h.mpr rfl

theorem Root.restore_eq (h : P.Root L bg q u b)
    (hu : ∀ w,‖w-u.2‖ ≤ ‖b-u.2‖ → P.Root L bg q u w → w = b) : P.restore L bg q u = b := by
  have he : nearestZero (fun w : Y => if P.Root L bg q u (u.2+w) then 0 else (1:ℕ)) = b-u.2 := by
    apply nearestZero_eq le_rfl
    · simp [h]
    intro w hw hz
    have hh : P.Root L bg q u (u.2+w) := by simpa using hz
    rw [eq_sub_iff_add_eq,add_comm];apply hu _ _ hh;simpa using hw
  simp only [restore,he,add_sub_cancel]

omit [Fintype ι] in
theorem Section.empty : (Profile.empty : Profile n ι).Section L bg q u u.2 Prod.snd := by
  refine ⟨rfl,continuousAt_snd,.of_forall fun _ => ?_⟩
  simp only [Root,offsets,mem_singleton_iff,solves,and_true,sub_eq_zero]

theorem shift_analytic (v : Y) (p : X × ℂ) : AnalyticAt ℂ (uncurry (shift v)) p :=
  (analyticAt_fst.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.smul analyticAt_const))

end Profile
end Hilbert16.Flags.Layout
