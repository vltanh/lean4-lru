"""Run with Python 3.10+ using only the standard library. No simulations."""
from fractions import Fraction as Q
from itertools import product, permutations


def play(word, size, k=2):
    times = {i: [] for i in set(word)}
    resident = set()
    for t,i in enumerate(word, 1):
        if i not in resident and len(resident) == size:
            # Break a tie at infinite age by lower count, then older evidence.
            j=min(resident, key=lambda x:(len(times[x]),times[x]))
            resident.remove(j)
        resident.add(i)
        times[i]=(times[i]+[t])[-k:]
    observed=''.join(i if t in times[i] else '-' for t,i in enumerate(word,1))
    return observed, ''.join(sorted(resident))

def reconstruct(w,k):
    """Recover the two-slot LRU-K state from chronological censored history."""
    x=w[-1]
    if set(w)<=set('-'+x):return x
    j=max(i for i,z in enumerate(w) if z not in ('-',x))
    u=w[j]
    candidates=[(w.index(z),z) for z in set(w)-{'-',x} if w.count(z)==k]
    if not candidates:return play(w.replace('-',x),2,k)[1]
    i,y=max(candidates)
    xx=sum(z in ('-',x) for z in w[i+1:j+1])
    return ''.join(sorted((x,u if xx>=k else y)))

def reconstruction_check():
    n=0
    for k in range(2,6):
        for length in range(1,10 if k==2 else 8):
            for seq in product('ABCD',repeat=length):
                w,state=play(''.join(seq),2,k)
                assert state==reconstruct(w,k)
                n+=1
    print(n,'four-label histories checked for two-slot reconstruction')
    for m in range(3,11):
        for k in range(2,11):
            guards='EFGHIJK'[:m-3]
            base='A'*(k-1)+'B'*k+''.join(z*k for z in guards)
            suffix='C'*k+'D'*(k-1)+'AD'
            assert play(base+'C'+suffix,m,k)==(base+'-'+suffix,'BCD'+guards)
            assert play(base+'D'+suffix,m,k)==(base+'-'+suffix,'ACD'+guards)
    print('Collision family checked for m=3..10, K=2..10')

def short_examples():
    for prefix in ['','ABCDABCD']:
        assert play(prefix+'ABBCCCDAD',3)==('-'*len(prefix)+'ABB-CCDAD','BCD')
        assert play(prefix+'ABBDCCDAD',3)==('-'*len(prefix)+'ABB-CCDAD','ACD')
    observed='C-BB-ACA'
    rows = []
    total = [0,0,0]
    for seq in product('ABC',repeat=8):
        word=''.join(seq)
        w,state=play(word,2)
        if w!=observed:continue
        rows.append((word,state))
        for perm in permutations((1,2,3)):
            weight=1
            for letter in word:
                weight *= perm['ABC'.index(letter)]
            for i,v in enumerate(perm):
                total[i]+=weight*v
    assert sorted(rows)==[('CABBAACA','AC'),('CBBBAACA','AC')]
    post=tuple(Q(u,sum(total)) for u in total)
    assert post==(Q(2,5),Q(8,25),Q(7,25))
    print('All 6561 words checked. Consistent histories and resident sets:',rows)
    print('Next A, B, C conditional probabilities:',*(str(q) for q in post))
    print('Full-state collision checked from empty and with common warm prefix.')

# Bound exp(-z) by the alternating series once terms are decreasing.
# Round outwards at 15 decimal places to keep powers small.
def exp_bound(z,upper):
    a=term=Q(1)
    for k in range(1,61 if upper else 62):
        term *= -z/k
        a+=term
    assert 0<z<60
    scale=10**15
    return Q(-((-a*scale)//1) if upper else (a*scale)//1,scale)

def numbers():
    h,r=4096,32
    p,q=Q(5,20512),Q(1,20512)
    assert h*p+r*q==1
    d=102560
    assert d*p==25
    w=(1-q)**d
    cover=1-(r-1)*w-h*(1-p)**d
    assert cover>0
    length=(1-w)/q+w/(p+r*q)
    progress=w*cover*(p+(r-1)*q)/(p+r*q)
    W=length/progress
    F=sum(1+(r-i)*q/(i*p) for i in range(1,r+1))
    risk=(1+(r-1)*q/p)*h*p*(1-p)**d*W
    upper=(r-1)*q+(p-q)*risk
    startup=h+1+(p-q)*F*W
    assert W < 3930000 and F<Q(51575,1000)
    assert risk<Q(392,10**6)
    assert upper<Q(15114,10**7)
    assert startup<43620
    assert upper/((r-1)*q)-1<Q(51,10**6)
    print('Cold residence time, upper bound:',float(W))
    print('Time-average cold core count, upper bound:',float(risk))
    print('Timeout miss rate, upper bound:',float(upper))
    print('Timeout additive cost, upper bound:',float(startup))
    return upper

if __name__=='__main__':
    short_examples()
    reconstruction_check()
    numbers()
