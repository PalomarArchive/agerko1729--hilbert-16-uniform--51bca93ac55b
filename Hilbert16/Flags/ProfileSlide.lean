module

public import Hilbert16.Flags.ProfileAnchor

@[expose] public section

/-! Translate an entire scalar trial to a solved input.
Its real Jacobian in the scalar is unchanged. -/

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


variable {w : Point n (ι→ℂ)} {t : ℂ} {r : ℝ}
local notation "𝓡" => P.restore L bg q
local notation "𝓚" => pivot L bg q D v 𝓡

def slide (u w : X) (t : ℂ) (p : X × ℂ) := (p.1+(w-u),p.2-t)

theorem slide_analytic (p : X × ℂ) : AnalyticAt ℂ (slide u w t) p :=
  (analyticAt_fst.add analyticAt_const).prod (analyticAt_snd.sub analyticAt_const)

omit [Fintype ι] in
theorem slide_here : slide u w t (u,t) = (w,0) := by simp [slide]

omit [Fintype ι] in
theorem shift_slide (p : X × ℂ) :
    uncurry (shift v) (slide u w t p) = shift v p.1 p.2+(w-shift v u t) := by
  refine Prod.ext rfl ?_
  change p.1.2+(w.2-u.2)+(p.2-t) • v = p.1.2+p.2 • v+(w.2-(u.2+t • v))
  rw [sub_smul];abel

theorem Capture.pivot (h : P.Capture L bg q (shift v u t) r)
    (hs : P.Section L bg q w (𝓡 (shift v u t)) 𝓡)
    (he : ∀ j,¬L.dep j → u.1 j = w.1 j) (hw : w.2 = 𝓡 (shift v u t)) :
    𝓚 =ᶠ[𝓝 (u,t)] 𝓚 ∘ slide u w t := by
  have ht := h.translate hs he hw
  filter_upwards [(shift_analytic v (u,t)).continuousAt.eventually ht] with p hp
  have hd : ∀ j,¬L.dep j → p.1.1 j = (slide u w t p).1.1 j := by
    intro j hj
    change p.1.1 j = p.1.1 j+(w.1 j-u.1 j)
    rw [he j hj,sub_self,add_zero]
  change (D.centralBranch q).root (point L bg p.1 (𝓡 (uncurry (shift v) p))) =
    (D.centralBranch q).root (point L bg (slide u w t p).1 (𝓡 (uncurry (shift v) (slide u w t p))))
  rw [hp,shift_slide,point_eq hd];rfl

theorem Capture.smooth_pivot (h : P.Capture L bg q (shift v u t) r)
    (hs : P.Section L bg q w (𝓡 (shift v u t)) 𝓡)
    (he : ∀ j,¬L.dep j → u.1 j = w.1 j) (hw : w.2 = 𝓡 (shift v u t))
    {k : ℕ} (hk : ContDiffAt ℝ k 𝓚 (w,0)) : ContDiffAt ℝ k 𝓚 (u,t) := by
  have ht : ContDiffAt ℝ k (slide u w t) (u,t) := (slide_analytic _).restrictScalars.contDiffAt
  rw [← slide_here (u:=u) (t:=t)] at hk
  exact (hk.comp _ ht).congr_of_eventuallyEq (h.pivot hs he hw)

end Profile
end Hilbert16.Flags.Layout
