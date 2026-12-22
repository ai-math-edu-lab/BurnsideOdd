import BurnsideOdd.Sp12EB
import Mathlib.Data.Finset.Sort

namespace BurnsideOdd.MiddlePhase

open S71b S71d GapMid RunCls RankR

variable {α : Type*}

theorem from_middle [DecidableEq α] {C A B L V R : List α}
    (h : P719.dM C A B = L ++ GapMid.pw V 10 ++ R) :
    let p := (P719.lcp C A).length
    let q := p+L.length
    p ≤ q ∧ q+10*V.length+(P719.dQ C A B).length ≤ C.length ∧ PowAt C V q 10 := by
  dsimp only
  have eq := P719.decomp C A B
  rw [h] at eq
  have len := congrArg List.length eq
  simp only [List.length_append,length_flatten_replicate] at len
  refine ⟨by omega,by omega,?_⟩
  have placed := powAt_of_eq (pre:=P719.lcp C A++L) (X:=V) (N:=10)
    (post:=R++P719.dQ C A B) (W:=C) (by simpa only [List.append_assoc] using eq.symm)
  simpa only [List.length_append] using placed

theorem from_pre {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {dec : Wd m → Wd m → Dec10 m} {A B l E r V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (p : Pre T (tieCR T) dec A B l E r V a₀ a₁ G kr mm 10 L R) :
    let C := Cw T dec l E r
    let q := q0 T dec l E r L
    (P719.lcp C l).length ≤ q ∧ q+10*V.length+(P719.dQ C l r).length ≤ C.length ∧
    PowAt C V q 10 ∧ V.rotate kr = w0 a₀ a₁ mm ++ G := by
  obtain ⟨lo,hi,power⟩ := from_middle (C:=Cw T dec l E r) (A:=l) (B:=r) p.2.2.2.1
  exact ⟨lo,hi,power,by simpa only [w0,List.append_assoc] using p.2.2.1.2.2.2.1⟩

theorem transport {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {tie : Wd m → ℕ → Bool}
    {X L M C S₀ S₁ : Wd m} {s₀ s₃ pp qq a b : ℕ}
    (st : WinLow.Stretch T tie X L M C s₀ s₃ pp qq S₀ S₁) (lo : pp≤a) (ord : a≤b) (hi : b≤qq) :
    let f := fun x => s₀+S₀.length+(x-pp)
    seg C (f a) (f b) = seg X a b := by
  obtain ⟨start,stop,pq,qX,parts,_⟩ := st
  have parts' : seg C s₀ s₃ = S₀ ++ (seg X pp qq ++ S₁) := by
    simpa only [List.append_assoc] using parts
  have len := GapMid.length_seg C start stop
  have raw := GapMid.length_seg X pq qX
  rw [parts',List.length_append,List.length_append,raw] at len
  obtain ⟨_,rest⟩ := GapMid.seg_split C S₀ _ start stop parts'
  obtain ⟨copy,_⟩ := GapMid.seg_split C (seg X pp qq) S₁ (by omega) stop rest
  rw [raw] at copy
  let c := s₀+S₀.length
  have back : pp+(c+(qq-pp)-c)=qq := by omega
  have eq := L718.seg_aligned (W:=C) (Z:=X) (c:=c) (d:=c+(qq-pp)) (g:=pp)
    (by dsimp [c];omega) (by omega) (by rwa [back]) (by rw [back];exact copy)
    (i:=c+(a-pp)) (ℓ:=b-a) (by omega) (by omega)
  dsimp only
  change seg C (c+(a-pp)) (c+(b-pp)) = seg X a b
  convert eq using 2 <;> omega

end BurnsideOdd.MiddlePhase
