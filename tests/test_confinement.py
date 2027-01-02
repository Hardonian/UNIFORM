import socket
import sys

from uniform_lab.confinement import run


def test_no_loopback_from_solver():
    with socket.socket() as server:
        server.bind(("127.0.0.1", 0))
        server.listen()
        with socket.create_connection(server.getsockname(), timeout=2), server.accept()[0]:
            pass
        probe = f"""
import socket
try:
    socket.create_connection({server.getsockname()!r},timeout=1)
except OSError:
    print("denied")
"""
        result = run([sys.executable, "-c", probe], capture_output=True, text=True, timeout=30)
        assert result.returncode == 0 and result.stdout.strip() == "denied", result
