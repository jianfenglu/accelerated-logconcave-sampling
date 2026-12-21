# Manuscript-to-Lean map

This map locates the main theorem and the last analytic-to-native interfaces
in the Version 13 formalization. It is not an inventory of every helper lemma.
The exact version paired with this project is the [v13 manuscript PDF](../../../../manuscripts/cold-start.pdf).

| Manuscript result | Lean declaration | What it verifies |
| --- | --- | --- |
| §1, main theorem (V01.07) | [V0808GainChronologicalClosed.actual](../../ColdStartV13/V0808GainChronologicalClosed.lean) | One universal parameter choice, and the native accuracy and resource guarantee in every dimension. |
| §6, final accuracy and scaling (V01.06) | [V0808OriginalGainTimeNative.native](../../ColdStartV13/V0808OriginalGainTimeNative.lean), discharged in [V0808GainChronologicalClosed.actual](../../ColdStartV13/V0808GainChronologicalClosed.lean) | Connects the original gain and time bounds to the native sampling theorem. The bridge itself takes premises; the final theorem proves them. |
| §6, chronological gain bound (V08.08) | [V0808GainChronologicalClosed.hGain](../../ColdStartV13/V0808GainChronologicalGainOnly.lean) | Original chronological gain estimate. |
| §6, full-tree bound (V08.08) | [V0808GainStarHfull.actual](../../ColdStartV13/V0808GainStarHfull.lean) | Original full-tree estimate. |
| Common-coefficient interface | [V0808GainNativeCommon.actual](../../ColdStartV13/V0808GainNativeCommon.lean) | Native interface for joining the two sides with the same coefficient. |

The exact statement and hypotheses are in
[V0107Main.NativeMain](../../ColdStartV13/V0107Main.lean).
See the [README](../../README.md) for the pinned build and axiom checks.
