module

public import Hilbert16.Flags.ProfileRoot
public import Hilbert16.Flags.ProfileSplit

@[expose] public section

/-! A scalar implicit section extends the graph of all earlier
equations, with local uniqueness in the full ambient space. -/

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


def pivot (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (q : ℕ) (D : Tree n (ι→ℂ) (n+1))
    (v : ι→ℂ) (s : X → Y) (p : X × ℂ) := (D.centralBranch q).root (point L bg p.1 (s (shift v p.1 p.2)))

variable {c : ℂ} {g : Point n (ι→ℂ) → ℂ}
local notation "K" => pivot L bg q D v s

omit [Fintype ι] in
theorem Root.step (h : P.Root L bg q (shift v u c) b) (hz : (D.centralBranch q).root (point L bg u b) = 0) :
    (P.step v D).Root L bg q u b := by
  exact ⟨⟨c,by rw [sub_sub];exact h.1⟩,h.2,hz⟩

theorem Section.extend (hs : P.Section L bg q (shift v u c) b s)
    (hc : g u = c) (hg : ContinuousAt g u)
    (hk : ∀ᶠ p in 𝓝 (u,c),K p = 0 ↔ p.2 = g p.1) :
    (P.step v D).Section L bg q u b (fun x => s (shift v x (g x))) := by
  have ht : Tendsto (fun x => (x,g x)) (𝓝 u) (𝓝 (u,c)) := hc ▸ continuousAt_id.prodMk hg
  have hx := (shift_analytic v (u,c)).continuousAt.tendsto.comp ht
  have hd : ∀ᶠ x in 𝓝 u,(P.step v D).Root L bg q x (s (shift v x (g x))) := by
    filter_upwards [hx.eventually hs.near,ht.eventually hk] with x ha he
    exact ha.step (he.mpr rfl)
  have hb : s (shift v u (g u)) = b := by rw [hc,hs.base]
  have h₀ := hd.self_of_nhds
  rw [hb] at h₀
  obtain ⟨A,hA⟩ := P.offset_split v D
  let d : X × Y → Y := fun p => (p.2-p.1.2)-(b-u.2)
  let t : X × Y → ℂ := fun p => c + A (d p)
  have ht' : Tendsto (fun p : X × Y => (p.1,t p)) (𝓝 (u,b)) (𝓝 (u,c)) := by
    have ha : Continuous (fun p : X × Y => (p.1,t p)) := by unfold t d;fun_prop
    simpa [d,t] using ha.continuousAt (x:=(u,b)) |>.tendsto
  have hu : Tendsto (fun p : X × Y => (shift v p.1 (t p),p.2)) (𝓝 (u,b)) (𝓝 (shift v u c,b)) :=
    ((shift_analytic v (u,c)).continuousAt.tendsto.comp ht').prodMk_nhds continuousAt_snd
  refine ⟨hb,?_,?_⟩
  · change Tendsto _ _ (𝓝 (s (shift v u (g u))))
    rw [hc];exact hs.continuous.tendsto.comp hx
  filter_upwards [continuousAt_fst.tendsto.eventually hd,ht'.eventually hk,hu.eventually hs.graph] with p hf hj hp
  refine ⟨fun h => ?_,fun he => he.symm ▸ hf⟩
  have hm := hA (d p) (offset_sub h.1 h₀.1)
  have hm' : p.2-(shift v p.1 (t p)).2 ∈ P.offsets := by
    convert offset_add hs.here.1 hm using 1
    dsimp [shift,t,d]
    rw [add_smul];abel
  have he : p.2 = s (shift v p.1 (t p)) := hp.mp ⟨hm',h.2.1⟩
  have hz : K (p.1,t p) = 0 := by
    change (D.centralBranch q).root (point L bg p.1 _) = 0
    rw [← he];exact h.2.2
  have he' : t p = g p.1 := hj.mp hz
  rwa [he'] at he

end Profile
end Hilbert16.Flags.Layout
