import BurnsideOdd.Sp12EA

namespace BurnsideOdd.LayoutStages

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem marked_forward_remnant (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i+1)) (hτ : 0 < τ) {a c L u S v K ρ : Wd m} {N : ℕ}
    (ra : (List.replicate n a).flatten ∈ T.Rel (i+1))
    (rc : (List.replicate n c).flatten ∈ T.Rel (i+1))
    (old : L ++ u ++ S ∈ T.Can i) (line : u <+: (List.replicate N a).flatten)
    (big : τ * a.length ≤ u.length)
    (maxL : ∀ (P : Wd m) (x : Fin m × Bool), L = P ++ [x] → ¬ FracPower a ([x] ++ u))
    (compl : TurnCompl n a u v)
    (output : T.can i (L ++ v ++ S) = K ++ ρ ++ S)
    (tail : ρ <:+ u) (hit : (List.replicate τ c).flatten <:+: ρ) :
    u = (List.replicate n a).flatten ++ v ∧ T.can i (L ++ v ++ S) = L ++ v ++ S := by
  obtain ⟨apos, _, pa, ca, lowa⟩ := T.toTower.root_facts h3 ra
  obtain ⟨cpos, _, pc, cc, lowc⟩ := T.toTower.root_facts h3 rc
  have leN : τ ≤ N := by
    have h := line.length_le
    rw [length_flatten_replicate] at h
    exact Nat.le_of_mul_le_mul_right (big.trans h) apos
  have first : (List.replicate τ a).flatten <+: u :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le leN) line
      (by rwa [length_flatten_replicate])
  obtain ⟨rest, hrest⟩ := first
  have seed : L ++ (List.replicate τ a).flatten ++ (rest ++ S) ∈ T.Can i := by
    rw [← hrest] at old
    simpa only [List.append_assoc] using old
  have longer := T.ih11 i hi a _ _ _ _ pa ca lowa seed seed (n+τ) (by omega)
  rw [List.replicate_add, List.flatten_append] at longer
  have bigold : L ++ ((List.replicate n a).flatten ++ u) ++ S ∈ T.Can i := by
    rw [← hrest]
    simpa only [List.append_assoc] using longer
  have more : (List.replicate n a).flatten ++ u <+: (List.replicate (n+N) a).flatten := by
    rw [List.replicate_add, List.flatten_append]
    exact (List.prefix_append_right_inj _).mpr line
  have pfx : u <+: (List.replicate n a).flatten ++ u :=
    S44b.prefix_pow_comparable line more (by simp)
  obtain ⟨B, hB⟩ := pfx
  obtain ⟨F,hF⟩ := tail
  obtain ⟨x,z,hz⟩ := hit
  have xin : K ++ ρ ++ S ∈ T.Can i := by
    rw [← output]
    exact T.toTower.can_mem i hi _
  have left : (K ++ x) ++ (List.replicate τ c).flatten ++ (z ++ S) ∈ T.Can i := by
    rw [← hz] at xin
    simpa only [List.append_assoc] using xin
  have right : (L ++ F ++ x) ++ (List.replicate τ c).flatten ++ (z ++ B ++ S) ∈ T.Can i := by
    rw [← hB, ← hF, ← hz] at bigold
    simpa only [List.append_assoc] using bigold
  have splice := T.ih11 i hi c _ _ _ _ pc cc lowc left right τ le_rfl
  have extended : (K ++ ρ) ++ B ++ S ∈ T.Can i := by
    rw [← hz]
    simpa only [List.append_assoc] using splice
  have turnEq := T.can_turn_eq hi (L := []) (Rr := []) compl
  have cv := (T.toTower.cls_eq_iff hi).mpr turnEq
  simp only [List.nil_append, List.append_nil, T.toTower.cls_append, T.toTower.cls_pow,
    T.toTower.cls_invRev] at cv
  have cb := congrArg (T.toTower.cls i) hB
  simp only [T.toTower.cls_append, T.toTower.cls_pow] at cb
  have vB : T.toTower.cls i v * T.toTower.cls i B = T.toTower.cls i u := by
    rw [cv, mul_assoc, cb]
    group
  have outcls := congrArg (T.toTower.cls i) output
  rw [T.toTower.cls_can hi] at outcls
  simp only [T.toTower.cls_append] at outcls
  have front := mul_right_cancel outcls
  have lit : (K ++ ρ) ++ B ++ S = L ++ u ++ S := by
    rw [← T.ih6 i hi _ extended, ← T.ih6 i hi _ old]
    apply (T.toTower.cls_eq_iff hi).mp
    simp only [T.toTower.cls_append]
    rw [← front, mul_assoc (T.toTower.cls i L) _ _, vB]
  have inner := List.append_cancel_right lit
  have bound : (ρ ++ B).length ≤ u.length := by
    by_contra! bad
    have suf : ρ ++ B <:+ L ++ u := by
      rw [← inner, List.append_assoc]
      exact List.suffix_append _ _
    obtain ⟨P,hP⟩ := suf
    have su : u <:+ ρ ++ B :=
      List.suffix_of_suffix_length_le (List.suffix_append L u) ⟨P,hP⟩ (by omega)
    obtain ⟨q,hq⟩ := su
    rcases List.eq_nil_or_concat q with rfl | ⟨q',y,hy⟩
    · simp only [List.nil_append] at hq
      rw [← hq] at bad
      exact (lt_irrefl _ bad).elim
    rw [List.concat_eq_append] at hy
    subst q
    have e : L = (P ++ q') ++ [y] := by
      rw [← hq] at hP
      apply List.append_cancel_right (bs := u)
      simpa only [List.append_assoc] using hP.symm
    apply maxL _ _ e
    have f : [y] ++ u <:+ ρ ++ B := by
      rw [← hq, List.append_assoc]
      exact List.suffix_append _ _
    have f' : ρ ++ B <:+ (List.replicate n a).flatten ++ u := by
      rw [← hB, ← hF, List.append_assoc]
      exact List.suffix_append _ _
    exact ⟨_, ((f.trans f').isInfix.trans more.isInfix)⟩
  have lB := congrArg List.length hB
  simp only [List.length_append, length_flatten_replicate] at lB bound
  rcases compl with neg | pos
  · have eq := congrArg List.length neg
    simp only [List.length_append, FreeGroup.invRev_length, length_flatten_replicate] at eq
    have rpos : 0 < ρ.length := by
      have h := (show (List.replicate τ c).flatten <:+: ρ from ⟨x,z,hz⟩).length_le
      rw [length_flatten_replicate] at h
      exact lt_of_lt_of_le (Nat.mul_pos hτ cpos) h
    omega
  · have vBword : v ++ B = u := by
      have h := hB
      nth_rw 1 [pos] at h
      rw [List.append_assoc] at h
      exact List.append_cancel_left h
    refine ⟨pos, ?_⟩
    rw [output]
    have e : K ++ ρ = L ++ v := by
      apply List.append_cancel_right (bs := B)
      simpa only [List.append_assoc, vBword] using inner
    rw [e]

end BurnsideOdd.LayoutStages
