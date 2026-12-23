def gravityMarketFlatnessChallenge : Prop :=
  ∀ gAB mAB gBC mBC gAC mAC : Int,
    ((gAB + mAB) + (gBC + mBC) = gAC + mAC) ↔
      ∃ pA pB pC : Int,
        pA + (gAB + mAB) = pB ∧
        pB + (gBC + mBC) = pC ∧
        pA + (gAC + mAC) = pC

theorem redshift_market_flatness : gravityMarketFlatnessChallenge := by
  intro gAB mAB gBC mBC gAC mAC
  constructor
  · intro h
    refine ⟨0, gAB + mAB, gAC + mAC, ?_, ?_, ?_⟩
    · simp
    · exact h
    · simp
  · rintro ⟨pA, pB, pC, hAB, hBC, hAC⟩
    have h : pA + ((gAB + mAB) + (gBC + mBC)) =
        pA + (gAC + mAC) := by
      calc
        pA + ((gAB + mAB) + (gBC + mBC)) =
            (pA + (gAB + mAB)) + (gBC + mBC) :=
              (Int.add_assoc pA (gAB + mAB) (gBC + mBC)).symm
        _ = pB + (gBC + mBC) := by rw [hAB]
        _ = pC := hBC
        _ = pA + (gAC + mAC) := hAC.symm
    exact Int.add_left_cancel h