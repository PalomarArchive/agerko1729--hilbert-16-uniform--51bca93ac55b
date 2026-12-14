module

public import Hilbert16.Flags.ProfileChecked

@[expose] public section

/-! A record of the central values and slopes of the
constraints. Its depthwise equalities are global, so it can be
transported along later changes of variables. -/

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

structure Entry (P : Profile n ι) (C : L.Register bg y) (J : Set Y) (v : Y) (D : Tree n Y (n+1)) where
  pivot : Tree n Y (n+1)
  fit : C.panel.Fits J pivot
  clean : pivot.Clean
  rows : ∀ i : Fin (n+1),(pivot.centralBranch (i.val+1)).root = (D.centralBranch (i.val+1)).root
  slope : Tree n Y (n+1)
  valid : C.panel.Fits J slope
  positive : slope.Clean
  value : slope.centerValue (lift y) ≠ 0
  slopes : ∀ i : Fin (n+1),(slope.centralBranch (i.val+1)).root = P.slope L bg v D i

def Record (P : Profile n ι) (C : L.Register bg y) (J : Set Y) :=
  (∀ j,∃ U,C.panel.Fits J U ∧ Coordinate U j) ∧ P.Each fun Q w U => Nonempty (Q.Entry C J w U)

theorem Entry.latest (hd : C.panel.Fits J D) (hc : D.Clean)
    (A : (P.motion L bg v).Derivative L bg D C J) (hv : (P.motion L bg v).partialTip D (lift y) ≠ 0) :
    Nonempty (P.Entry C J v D) :=
  ⟨⟨D,hd,hc,fun _ => rfl,A.tree,A.fits,A.clean,by rw [A.tip];exact hv,fun i => A.rows _ i.isLt⟩⟩

variable (h : C.panel.Transports H.panel J K (n+1))
include h

theorem Entry.transport (R : P.Entry C J v D) : Nonempty (P.Entry H K v D) := by
  obtain ⟨E,he,hu,_,hr⟩ := h _ R.fit
  obtain ⟨T,ht,hw,_,hs⟩ := h _ R.valid
  obtain ⟨hc,_,hr⟩ := hr R.clean
  obtain ⟨hp,hy,hs⟩ := hs R.positive
  exact ⟨⟨E,he,hc,fun i => (hr.branch hu i.isLt).trans (R.rows i),T,ht,hp,by rw [hy];exact R.value,
    fun i => (hs.branch hw i.isLt).trans (R.slopes i)⟩⟩

theorem Record.transport (hr : P.Record C J) : P.Record H K := by
  constructor
  · intro j
    obtain ⟨U,hu,hc⟩ := hr.1 j
    exact hc.carry hu h
  exact hr.2.mono fun _ _ _ hh => hh.some.transport h

theorem Record.extend (hr : P.Record C J) (hd : C.panel.Fits J D) (hc : D.Clean)
    (A : (P.motion L bg v).Derivative L bg D C J) (hv : (P.motion L bg v).partialTip D (lift y) ≠ 0) :
    (P.step v D).Record H K := by
  have he : (P.step v D).Record C J := ⟨hr.1,hr.2,Entry.latest hd hc A hv⟩
  exact he.transport h

end Profile
end Hilbert16.Flags.Layout
