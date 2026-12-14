module

public import Hilbert16.Flags.LinkIterate
public import Hilbert16.Flags.ProfileProgress

@[expose] public section

/-!
# Successive implicit changes of variables

The old joint section supplies the pivot and the denominator estimates.
Comparison along the connecting segments transfers every expansion test.
The new section retains the differential data needed for another solve.
-/

namespace Hilbert16.Flags.RealProfile

theorem transitions : Transitions where
  step := by
    intro α ι _ l _ f n L bg y P g M v A c F h hs ha hp hf
    obtain ⟨hv,h',J,hJ,hh⟩ := h.progress hs ha hp hf
    refine ⟨(hv 0).pivots.1,h',h.next_saved h' hf hJ ?_ ?_⟩
    · exact hh.mono fun _ ht => ⟨ht.safety,ht.limited⟩
    exact hh.mono fun _ ht => ⟨ht.old,ht.next,ht.fits,ht.unit,ht.slope⟩

end Hilbert16.Flags.RealProfile
