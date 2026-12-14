module

public import Hilbert16.Flags.Intrinsic.ColumnStep
public import Hilbert16.Flags.SeamAdvance

@[expose] public section

/-! A real zero close to the origin of the independent
vertical slot is the one used in the next analytic state. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.RealProfile
open Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {y v : ι → ℝ} {g : α → ℂ × (ι→ℂ) → ι→ℂ} {F : α → ℂ × (ι→ℂ) → ℂ} {c : ℝ}
  {a : β→α} {u : β→ι→ℝ} {t : β→ℝ}
local notation "G" => inheritState v F g
local notation "w" => (fun x => (0,lift (u x)+(t x:ℂ) • lift v))
attribute [local irreducible] root scalar

lemma Pivot.inherits (h : Pivot (moving l 0) y v F c) (ha : Tendsto a m l)
    (hu : Tendsto u m (𝓝 y)) (ht : Tendsto t m (𝓝 0)) (hz : ∀ᶠ x in m,F (a x) (w x)=0) :
    ∀ᶠ x in m,G (a x) (0,lift (u x)) = g (a x) (w x) := by
  let q := fun x => ((a x,(0:ℝ)),u x)
  have hq : Tendsto q m (moving l 0 ×ˢ 𝓝 y) :=
    (ha.prodMk (tendsto_principal.mpr (.of_forall fun _ => by simp))).prodMk hu
  have hv (x) : displace v (enter (parameter (q x)),t x) = w x := by
    apply Prod.ext
    · change 0+(t x:ℂ)*0=0;ring
    · rfl
  filter_upwards [hz,hq.eventually h.branch.2.1,(hq.prodMk ht).eventually h.branch.2.2] with x hz hx he
  have hu : t x = scalar v F (q x) := by
    apply he
    rw [readField,offset_parameter,enter_move,hv];exact hz
  change g (a x) (next v F (q x).1.1 (enter (parameter (q x)))) = _
  rw [next,hx.1.value,←hu,hv]

end Hilbert16.Flags.RealProfile

namespace Hilbert16.Flags.Layout.Profile.Columns
open Transfer Complexify
variable {ι : Type} {n : ℕ} {P : Profile n ι} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] (C : Columns P (E × ℝ))
  (D : Tree n (ι→ℂ) (n+1)) {y : ι→ℝ} {e : E} {c : ℝ}
local notation "U" => (E × ℝ)

lemma window_split (h : C.prj (lift y)=incline U (e,c)) (z : E) (r : ℝ) :
    C.window y (incline U (z,r))=(C.step D).window y (incline E z)+((r-c:ℝ):ℂ) • lift C.vertical := by
  rw [C.window_factor D,h,extendArrow_eq,←map_sub,extendMap_eq]
  rfl

end Hilbert16.Flags.Layout.Profile.Columns
