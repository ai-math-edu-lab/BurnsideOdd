import BurnsideOdd.Sp12AOMirror

namespace BurnsideOdd.UnpreparedRight

theorem same_short_ray {α : Type*} {p a b k : ℕ} {c A B : ℕ → α}
    (hp : 0<p) (ha : 0<a) (hb : 0<b) (room : 2*(a+b)≤p)
    (cp : ∀ i, c (i+p)=c i) (ap : ∀ i, A (i+a)=A i) (bp : ∀ i, B (i+b)=B i)
    (mark : ∀ i, i<p → A i=c i) (tail : ∀ i, i<p → B i=c (k+i)) :
    ∃ s t : ℕ, ∀ i, A (s+i)=B (t+i) := by
  let r := k%p
  have hr : r<p := Nat.mod_lt _ hp
  have align (i) : c (k+i)=c (r+i) := by
    rw [periodic_mod cp (k+i),periodic_mod cp (r+i)]
    congr 1
    exact (Nat.mod_add_mod k p i).symm
  by_cases half : 2*r≤p
  · refine ⟨r,0,?_⟩
    simp only [Nat.zero_add]
    exact (lemma_4_9 (x:=fun i => A (r+i)) (y:=B) (N:=p-r) ha hb
      (fun i => by rw [←Nat.add_assoc,ap]) bp
      (fun i hi => by rw [mark _ (by omega),tail i (by omega),align]) (by omega)).2
  · refine ⟨0,p-r,?_⟩
    simp only [Nat.zero_add]
    exact (lemma_4_9 (x:=A) (y:=fun i => B ((p-r)+i)) (N:=r) ha hb ap
      (fun i => by rw [←Nat.add_assoc,bp])
      (fun i hi => by
        rw [mark _ (by omega),tail _ (by omega),align,
          show r+(p-r+i)=i+p by omega,cp]) (by omega)).2

end BurnsideOdd.UnpreparedRight
