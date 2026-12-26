"""Finite quadrature test for the sech^2 cusp. Run with python3.12."""
from math import comb, prod, pi, sqrt
from mpmath import iv
import numpy as np
from claim1_phase_fit import rule


def terms():
    # 3 - 4 cos(z) + cos(2z), times sin^8(2k). Return integer frequencies
    # (s, 4t) and numerator of each coefficient over 256.
    for s, weight in enumerate((3, -4, 1)):
        for j in range(-4, 5):
            yield s, 5*s+16*j, weight*(-1 if j % 2 else 1)*comb(8, j+4)


def interval_limit(quantum, blur):
    """Gaussian trapezoidal rule with strip and real tail enclosures."""
    a = iv.mpf
    iv.dps = 25
    total = a(0)
    # Combine the Fourier terms before integration. Input width of k is one.
    rows = []
    for s, four_t, w in terms():
        t = a(four_t)/4
        m = w*iv.exp(-((s*s+t*t)*(a(blur)**2)/2+a(s*s)/8))/256
        rows.append((s, t, m))
    for j in range(901):
        k = a(j)/100
        x = iv.pi*k**3/2
        y = iv.pi*k/8 if quantum else a(0)
        value = sum(m*iv.cos(s*x+s**3*y-t*k) for s, t, m in rows)
        total += (1 if not j else 2)*iv.exp(-k*k/2)*value
    # At imaginary height 1/24 the L1 bound is < 6. The tails omitted
    # beyond nine are smaller than 1e-18 per normalized reading.
    error = 8*(12/(iv.exp(200*iv.pi/24)-1)+a("1e-18"))
    return total/(100*iv.sqrt(2*iv.pi)) + iv.mpf([-1, 1])*error


def residual():
    eta = iv.mpf('1e-7')
    def word_bound(m, start):
        return sum(comb(m, r)*(3*m*eta)**r
                   *iv.sqrt(prod(range(1, 2*(m+2*r), 2)))
                   for r in range(start, m+1))
    value = iv.pi*(word_bound(4, 1)/3+eta*word_bound(6, 0)/5)
    assert value < iv.mpf('.00053')
    return value


def split(n, eps, extent=8, resolution=8):
    """Independent check with the original nonlinear fitted split propagator."""
    # The box is fixed in x / eps^(1/4), Fourier cutoff in k = p / eps^(1/4).
    size = 1 << (int(2*extent*resolution/(pi*sqrt(eps))).bit_length())
    dx = 2*extent/(size*sqrt(eps))
    x = np.arange(size)*dx
    x[x >= size*dx/2] -= size*dx
    k = 2*pi*np.fft.fftfreq(size, d=dx)
    a = np.exp(-x*x)
    a /= np.linalg.norm(a)
    potential = np.tanh(eps**.75*x)**2/2
    phases = {}
    for w, flag, drift in rule(n, 'fit'):
        assert not flag
        if w not in phases:
            phases[w] = np.exp(-1j*w*potential/eps)
        a = a*phases[w]
        if drift:
            a = np.fft.ifft(np.fft.fft(a)*np.exp(-.5j*drift*k*k/sqrt(eps)))
    assert abs(np.linalg.norm(a)-1) < 1e-10
    # Weyl displacement by (s,t) translates x by t with midpoint phase.
    result = 0.
    for s, four_t, w in terms():
        t = four_t/4
        shifted = np.fft.ifft(np.fft.fft(a)*np.exp(1j*t*k))
        reading = np.vdot(a, np.exp(1j*s*(x+t/2))*shifted).real
        result += w/256*np.exp(-.03**2*(s*s+t*t)/2)*reading
    return size, result


if __name__ == '__main__':
    assert sum(abs(w) for _, _, w in terms()) == 8*256
    for quantum, blur, lo, hi in [(False, '.03', '.10697', '.10698'),
                                   (True, '.03', '-.02616', '-.02615'),
                                   (True, '.1', '.03278', '.03280')]:
        val = interval_limit(quantum, blur)
        print('quantum', quantum, 'blur', blur, 'score', val)
        assert iv.mpf(lo) < val < iv.mpf(hi)
    print('state error at eps=1e-14', residual())
    for eps in (1e-4, 1e-5, 1e-6):
        x = split(96, eps)
        y = split(192, eps)
        z = split(192, eps, 10, 10)
        print('eps', eps, '96, 192, enlarged 192', x, y, z)
        assert abs(y[1]-z[1]) < 1e-6
