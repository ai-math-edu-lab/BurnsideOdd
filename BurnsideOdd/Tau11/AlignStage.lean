import BurnsideOdd.Tau11.SelectedCells

namespace BurnsideOdd.LayoutStageNs
open RankCtx

variable {α : Type*}

theorem displaced_cuts {n k : ℕ} {b D H J F M : List α}
    (short : D ++ H ++ J <+: (List.replicate n b).flatten)
    (long : F ++ M <+: (List.replicate n b).flatten)
    (fit : H.length + J.length ≤ k*b.length)
    (near : F.length ≤ k*b.length + D.length)
    (reserve : (k+k)*b.length + D.length + H.length ≤ (F ++ M).length)
    (laps : k+k ≤ n) :
    ∃ K f tail,
      D ++ H ++ K = (List.replicate k b).flatten ++ D ∧
      F ++ f = (List.replicate k b).flatten ++ D ∧
      M = f ++ H ++ K ++ H ++ tail ∧ J <+: K := by
  let B := (List.replicate k b).flatten
  let ray := (List.replicate n b).flatten
  have len : B.length = k*b.length := length_flatten_replicate _ _
  have split : ray = B ++ B ++ (List.replicate (n-(k+k)) b).flatten := by
    dsimp only [ray,B]
    conv_lhs => rw [show n = (k+k)+(n-(k+k)) by omega]
    simp only [List.replicate_add,List.flatten_append]
  have dh := (List.prefix_append (D++H) J).trans short
  have tailPre : D ++ H <+: (List.replicate (n-(k+k)) b).flatten := by
    have pr := @TowerFull.pow_prefix_le α b (n-(k+k)) n (by omega)
    apply List.prefix_of_prefix_length_le dh pr
    have lenLong := long.length_le
    rw [length_flatten_replicate] at lenLong ⊢
    have calcLen : n*b.length = (k+k)*b.length + (n-(k+k))*b.length := by
      rw [← Nat.add_mul,Nat.add_sub_of_le laps]
    simp only [List.length_append]
    omega
  have endPre : B ++ B ++ (D ++ H) <+: ray := by
    rw [split]; exact (List.prefix_append_right_inj (B++B)).mpr tailPre
  have t1 : B ++ (D++H) <+: ray := by
    obtain ⟨T,ht⟩ := tailPre
    have hp : B ++ (D++H) <+: (List.replicate (k+(n-(k+k))) b).flatten := by
      rw [List.replicate_add,List.flatten_append,← ht]
      exact (List.prefix_append_right_inj B).mpr (List.prefix_append _ _)
    exact hp.trans (TowerFull.pow_prefix_le (by omega))
  have cut : B ++ D <+: ray := (by
    simpa only [List.append_assoc] using (List.prefix_append (B++D) H) :
    B ++ D <+: B ++ (D++H)) |>.trans t1
  obtain ⟨K,ek⟩ := List.prefix_of_prefix_length_le dh cut
    (by simp only [List.length_append,len]; omega)
  obtain ⟨f,ef⟩ := List.prefix_of_prefix_length_le ((List.prefix_append F M).trans long) cut
    (by simpa only [List.length_append,len] using near)
  obtain ⟨tail,et⟩ := List.prefix_of_prefix_length_le endPre long
    (by simpa only [List.length_append,len,Nat.add_mul,Nat.add_assoc] using reserve)
  have all : M = f ++ H ++ K ++ H ++ tail := by
    apply List.append_cancel_left (as:=F)
    calc
      F ++ M = B ++ B ++ (D ++ H) ++ tail := et.symm
      _ = B ++ ((D ++ H ++ K) ++ H) ++ tail := by rw [ek]; simp only [List.append_assoc]
      _ = (B ++ D) ++ H ++ K ++ H ++ tail := by simp only [List.append_assoc]
      _ = F ++ (f ++ H ++ K ++ H ++ tail) := by rw [← ef]; simp only [List.append_assoc]
  have part : D ++ H ++ J <+: B ++ D :=
    List.prefix_of_prefix_length_le short cut (by simp only [List.length_append,len]; omega)
  rw [← ek] at part
  exact ⟨K,f,tail,ek,ef,all,(List.prefix_append_right_inj (D++H)).mp part⟩

end BurnsideOdd.LayoutStageNs
