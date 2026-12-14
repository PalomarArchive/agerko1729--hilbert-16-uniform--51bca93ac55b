module

public import Hilbert16.Flags.ProfileCapture

@[expose] public section

/-! A quantitative uniqueness radius for the extended system.
The split functional is independent of the scale inputs. -/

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


variable {r R S : ℝ} {g : Point n (ι→ℂ) → ℂ}
local notation "𝓡" => P.restore L bg q
local notation "𝓚" => pivot L bg q D v 𝓡

theorem Capture.unique_step {F : Y →L[ℂ] ℂ}
    (hf : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hr : ‖F‖*r ≤ R) (hs : r+R*‖v‖ ≤ S)
    (hc : ∀ c,‖c‖ ≤ R → P.Capture L bg q (shift v u c) S)
    (hk : ∀ᶠ x in 𝓝 u,∀ c,‖c‖ ≤ R → 𝓚 (x,c) = 0 → c = g x) :
    ∀ᶠ x in 𝓝 u,∀ a,‖a-x.2‖ ≤ r → (P.step v D).Root L bg q x a → a = 𝓡 (shift v x (g x)) := by
  have ht : ∀ᶠ x in 𝓝 u,∀ c ∈ Metric.closedBall (0:ℂ) R,
      ∀ a,‖a-(shift v x c).2‖ ≤ S → P.Root L bg q (shift v x c) a → a = 𝓡 (shift v x c) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro c he
    exact (shift_analytic v (u,c)).continuousAt.eventually (hc c (mem_closedBall_zero_iff.mp he)).unique
  filter_upwards [ht,hk] with x ht hk a ha h
  let c := F (a-x.2)
  have he : ‖c‖ ≤ R := (F.le_opNorm_of_le ha).trans hr
  have hu : ‖a-(shift v x c).2‖ ≤ S := by
    change ‖a-(x.2+c • v)‖ ≤ S
    rw [← sub_sub]
    refine (norm_sub_le ..).trans ((add_le_add ha ?_).trans hs)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  have hd : P.Root L bg q (shift v x c) a := by
    refine ⟨?_,h.2.1⟩
    change a-(x.2+c • v) ∈ P.offsets
    rw [← sub_sub];exact hf _ h.1
  have ha' := ht c (mem_closedBall_zero_iff.mpr he) a hu hd
  have hz : 𝓚 (x,c) = 0 := by unfold pivot;rw [← ha'];exact h.2.2
  rwa [hk c he hz] at ha'

theorem Capture.install {F : Y →L[ℂ] ℂ}
    (hf : ∀ w ∈ (P.step v D).offsets,w-F w • v ∈ P.offsets)
    (hr : ‖F‖*r ≤ R) (hs : r+R*‖v‖ ≤ S)
    (hc : ∀ c,‖c‖ ≤ R → P.Capture L bg q (shift v u c) S)
    (hk : ∀ᶠ x in 𝓝 u,∀ c,‖c‖ ≤ R → 𝓚 (x,c) = 0 → c = g x)
    (hg : ContinuousAt g u) (he : ‖g u‖ ≤ R) (hz : ∀ᶠ x in 𝓝 u,𝓚 (x,g x) = 0)
    (hd : ‖𝓡 (shift v u (g u))-u.2‖ < r) :
    ((P.step v D).restore L bg q =ᶠ[𝓝 u] fun x => 𝓡 (shift v x (g x))) ∧ (P.step v D).Capture L bg q u r := by
  have h := hc _ he
  have ht : ContinuousAt (fun x => shift v x (g x)) u :=
    (shift_analytic v (u,g u)).continuousAt.comp_of_eq (continuousAt_id.prodMk hg) rfl
  refine capture_of_bound (h.continuous.comp_of_eq ht rfl) hd ?_ (unique_step hf hr hs hc hk)
  filter_upwards [ht.eventually h.near,hz] with x hh hz
  exact hh.step hz

end Profile
end Hilbert16.Flags.Layout
